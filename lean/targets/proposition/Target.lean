import Mathlib

noncomputable def ramseyResidue (p x : ℝ) : ℝ := x - (⌊x/p⌋ : ℝ) * p

noncomputable def ramseyCircleGap (p : ℝ) (m : ℕ) (u β : ℝ) : ℝ := by
  classical
  let xs := ((Finset.range m).image fun k =>
    ramseyResidue p (-u*(k : ℝ)^2-β*k)).sort (· ≤ ·)
  let adjacent := (xs.zip xs.tail).map (fun pair => pair.2-pair.1)
  exact (adjacent ++ [p + xs.headD 0 - xs.getLastD 0]).foldl max 0

noncomputable def ramseyMaxGap (p : ℝ) (m : ℕ) (u : ℝ) : ℝ :=
  sSup (Set.range fun β : ℝ => ramseyCircleGap p m u β)

def ramseyCongruentToInterval (t v : ℝ) (bounds : Set ℝ) : Prop :=
  ∃ x ∈ bounds, ∃ z : ℤ, v = x + z*t

noncomputable def ramseySphericalColor (p s : ℕ) {n : ℕ}
    (a : EuclideanSpace ℝ (Fin n)) : Bool :=
  decide (⌊‖a‖^2⌋ % (p : ℤ) < (s : ℤ))

def ramseyAvoidsColor {n : ℕ} (c : EuclideanSpace ℝ (Fin n) → Bool)
    (length : ℕ) (squaredSpacing : ℝ) (color : Bool) : Prop :=
  ∀ a d, ‖d‖^2 = squaredSpacing → ∃ j : Fin length, c (a+j.val • d) ≠ color

def ramseyColoringCriterion : Prop :=
  ∀ p s n r M : ℕ, 2 ≤ p → 1 ≤ s → s < p → 2 ≤ r → 2 ≤ M →
    ∀ R U : ℝ, 0 < R → 0 < U →
    (ramseyMaxGap p r R ≤ (p : ℝ) - s →
      ramseyAvoidsColor (ramseySphericalColor (n:=n) p s) r R true) ∧
    (ramseyMaxGap p M U ≤ (s : ℝ) →
      ramseyAvoidsColor (ramseySphericalColor (n:=n) p s) M U false) ∧
    (4*s < p → ramseyCongruentToInterval ((p : ℝ)/2) R (Set.Icc (s : ℝ) ((p : ℝ)/2-(s : ℝ))) →
      ramseyAvoidsColor (ramseySphericalColor (n:=n) p s) 3 R true)

def wishpool_target_prop : Prop :=
  ramseyColoringCriterion
