/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Control.NearestNeighborEstimate

/-!
# State-switching feedback from a nearest-neighbor estimate

The feedback law of Guo's Remark 4.1, defined by recursion on time from the nearest-neighbor
estimate. See L. Guo, *Exploring the capability and limits of the feedback mechanism*,
Proc. ICM 2002, Vol. III, [arXiv:math/0305011v1], Remark 4.1.

[arXiv:math/0305011v1]: https://arxiv.org/abs/math/0305011v1
-/

@[expose] public section

namespace MathlibExt.Analysis.Control

/-- **State-switching feedback from a nearest-neighbor estimate.** For a threshold `ε` and a
real reference sequence `r` prescribed in advance, `stateSwitchingFeedback ε r t y` is the input
at time `t` for the observation history `y` through `t`. The initial input is zero. At time
`t = n + 1`, the past controls are the law's own values on the prefixes of `y`, and the input is
minus `nearestNeighborEstimate` plus a switch: if the distance from `y_t` to the nearest earlier
observation exceeds `ε`, the midpoint of the least and greatest observations through `t`;
otherwise the reference value `r (t + 1)`. Equality selects the reference branch. The zero
input initializes the law before a recorded transition is available; Guo takes `ε > 0` and a
bounded reference, which the law itself does not use. -/
noncomputable def stateSwitchingFeedback (ε : ℝ) (r : ℕ → ℝ) :
    (t : ℕ) → (Fin (t + 1) → ℝ) → ℝ
  | 0, _ => 0
  | n + 1, y =>
    let u (i : Fin (n + 1)) : ℝ := stateSwitchingFeedback ε r i.val
      (fun j : Fin (i.val + 1) => y (Fin.castLE (by omega) j))
    let distance (i : Fin (n + 1)) : ℝ := |y (Fin.last (n + 1)) - y i.castSucc|
    let d := (Finset.univ.image distance).min' (Finset.univ_nonempty.image distance)
    let lower := (Finset.univ.image y).min' (Finset.univ_nonempty.image y)
    let upper := (Finset.univ.image y).max' (Finset.univ_nonempty.image y);
    -nearestNeighborEstimate y u + (if ε < d then (lower + upper) / 2 else r (n + 2))
termination_by t => t
decreasing_by omega

@[simp] theorem stateSwitchingFeedback_zero (ε : ℝ) (r : ℕ → ℝ) (y : Fin 1 → ℝ) :
    stateSwitchingFeedback ε r 0 y = 0 := by
  rw [stateSwitchingFeedback]

theorem stateSwitchingFeedback_succ (ε : ℝ) (r : ℕ → ℝ) (n : ℕ) (y : Fin (n + 2) → ℝ) :
    stateSwitchingFeedback ε r (n + 1) y =
      let u (i : Fin (n + 1)) : ℝ := stateSwitchingFeedback ε r i.val
        (fun j : Fin (i.val + 1) => y (Fin.castLE (by omega) j))
      let distance (i : Fin (n + 1)) : ℝ := |y (Fin.last (n + 1)) - y i.castSucc|
      let d := (Finset.univ.image distance).min' (Finset.univ_nonempty.image distance)
      let lower := (Finset.univ.image y).min' (Finset.univ_nonempty.image y)
      let upper := (Finset.univ.image y).max' (Finset.univ_nonempty.image y);
      -nearestNeighborEstimate y u + (if ε < d then (lower + upper) / 2 else r (n + 2)) := by
  rw [stateSwitchingFeedback]

end MathlibExt.Analysis.Control
