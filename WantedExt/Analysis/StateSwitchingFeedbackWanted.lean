/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Control.NearestNeighborEstimate

namespace MathlibExt.Analysis.Control

open Classical in
/-- **State-switching feedback from a nearest-neighbor estimate.** For a positive threshold
`ε` and a bounded real reference sequence `r` prescribed in advance, there is a feedback map
on every finite observation history. Its initial input is zero. At time `t = n + 1`, the
estimate uses past controls computed on their respective prefixes. If the distance to the
nearest earlier observation exceeds `ε`, the input is minus the estimate plus the midpoint
of the observed minimum and maximum; otherwise it is minus the estimate plus `r (t + 1)`.
Equality selects the reference branch. The reference is prescribed, so every input depends
only on observations through its own time. The estimate takes the least index in a tie;
the minimum distance is independent of this convention.
See L. Guo, *Exploring the capability and limits of the feedback mechanism*, Proc. ICM 2002,
Vol. III, [arXiv:math/0305011v1](https://arxiv.org/abs/math/0305011v1), Remark 4.1, pp. 6–7.
The zero input initializes the law before a recorded transition is available. -/
theorem_wanted exists_state_switching_feedback (ε : ℝ) (hε : 0 < ε) (r : ℕ → ℝ)
    (hr : ∃ M : ℝ, ∀ t : ℕ, |r t| ≤ M) :
    ∃ feedback : (t : ℕ) → (Fin (t + 1) → ℝ) → ℝ,
      (∀ y : Fin 1 → ℝ, feedback 0 y = 0) ∧
      ∀ (n : ℕ) (y : Fin (n + 2) → ℝ),
        let u (i : Fin (n + 1)) : ℝ := feedback i.val
          (fun j : Fin (i.val + 1) =>
            y (Fin.castLE (Nat.le_succ_of_le (Nat.succ_le_of_lt i.isLt)) j))
        let distance (i : Fin (n + 1)) : ℝ := |y (Fin.last (n + 1)) - y i.castSucc|
        let d := (Finset.univ.image distance).min' (Finset.univ_nonempty.image distance)
        let lower := (Finset.univ.image y).min' (Finset.univ_nonempty.image y)
        let upper := (Finset.univ.image y).max' (Finset.univ_nonempty.image y)
        feedback (n + 1) y = -nearestNeighborEstimate y u +
          (if ε < d then (lower + upper) / 2 else r (n + 2))

end MathlibExt.Analysis.Control
