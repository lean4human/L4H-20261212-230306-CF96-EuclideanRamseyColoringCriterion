import Target
import RamseyColor.Criterion

theorem wishpool_solution : wishpool_target_prop := by
  intro p s n r M hp _ hsp hr hM R U _ _
  have hp' : 0 < p := by omega
  have hr' : 0 < r := by omega
  have hM' : 0 < M := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact RamseyColor.gap_avoids hp' hsp hr' R false h
  · intro h
    exact RamseyColor.gap_avoids hp' hsp hM' U true h
  · intro _ h
    exact RamseyColor.triple_avoids hp' h
