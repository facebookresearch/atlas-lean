# Align

Best-first global alignment starting from a feasible zip-and-gap incumbent. For integer scores
with `s.mismatch ≤ s.matchScore` and `2 * s.gap ≤ s.matchScore`, its score is the Needleman–Wunsch
optimum (`align_correct`). Outside these conditions the search may return a suboptimal seed.
