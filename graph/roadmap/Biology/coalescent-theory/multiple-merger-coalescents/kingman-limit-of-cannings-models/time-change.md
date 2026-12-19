# Time Change

The **random time change** `τ_N(t) = min {s ≥ 1 | ∑_{r=1}^{s} c_N(r) ≥ t}` of Koskela, Jenkins,
Johansen and Spanò 2020 (Section 2), driven by the pair-merger probabilities of the parent maps `A`:
in the indexing by steps, the least `s ≥ 1` with `t ≤ ∑_{r < s} pairMergerProb (A r)`. It is the
number of generations back that the genealogy has to be traced for its pair mergers to accumulate
`t`. It is Mathlib's hitting time `MeasureTheory.hittingAfter` of the set `[t, ∞)` by the partial
sums `s ↦ ∑_{r < s} pairMergerProb (A r)`, from time `1`; its value lies in `ℕ∞ = WithTop ℕ` and is
`⊤` when the partial sums never reach `t` (`timeChange_eq_top_iff`). It is `1` for `t ≤ 0`
(`timeChange_of_nonpos`), at least `1` (`one_le_timeChange`) and nondecreasing in `t`
(`timeChange_mono`), and for random parent maps it is a stopping time of every filtration to which
the partial sums are adapted (`isStoppingTime_timeChange`).
