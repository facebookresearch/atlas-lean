/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.LogisticMapFixedPointsAndMultipliers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Two-step error at the positive logistic fixed point

For the logistic map `f_r(x) = r x (1 - x)` and its positive fixed point `p = 1 - 1 / r`, one step
multiplies the error by `1 - r x`: `f_r(x) - p = (1 - r x) (x - p)`. Two steps multiply it by
`(1 - r x) (1 - r f_r(x))`, and for `2 < r ≤ 3` and `1 / r < x < p` this factor lies strictly
between `-1` and `1`.

Source: Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, §11.1, (11.4).
-/

namespace MetaMathlibExt

open MathlibExt.Dynamics.LogisticMapFixedPointsAndMultipliersWanted

@[expose] public section

/-- **Two-step error at the positive logistic fixed point.** Let $2 < r \le 3$. For the logistic
map $f_r(x) = r x (1 - x)$ on $[0, 1]$, put $p = 1 - 1/r$. If $x \in [0, 1]$ differs from this fixed
point, then the signed error after two steps satisfies
$\frac{f_r(f_r(x)) - p}{x - p} = (1 - r x)(1 - r f_r(x))$. The product on the right has absolute
value less than one for $1/r < x < p$.

Source: Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS Graduate
Studies in Mathematics 140, §11.1, p. 293, (11.4) and the sentence following it. -/
public theorem logisticMap_two_step_error {r x : ℝ} (hr2 : 2 < r) (hr3 : r ≤ 3)
    (_hx : x ∈ Set.Icc (0 : ℝ) 1) (hxp : x ≠ 1 - 1 / r) :
    (logisticMap r (logisticMap r x) - (1 - 1 / r)) / (x - (1 - 1 / r)) =
        (1 - r * x) * (1 - r * logisticMap r x) ∧
      (1 / r < x → x < 1 - 1 / r → |(1 - r * x) * (1 - r * logisticMap r x)| < 1) := by
  have hr0 : 0 < r := by linarith
  refine ⟨?_, fun h1 h2 => ?_⟩
  · rw [div_eq_iff (sub_ne_zero.mpr hxp)]
    unfold logisticMap
    field_simp
    ring
  · have hrx1 : 1 < r * x := by rwa [div_lt_iff₀ hr0, mul_comm] at h1
    have hrx2 : r * x < r - 1 := by
      have h' : r * (x + 1 / r) < r * 1 :=
        mul_lt_mul_of_pos_left ((lt_sub_iff_add_lt).mp h2) hr0
      rw [mul_add, mul_one_div_cancel hr0.ne'] at h'
      linarith
    unfold logisticMap
    rw [abs_lt]
    constructor <;> nlinarith [hr0, hrx1, hrx2,
      mul_pos (sub_pos.mpr hrx1) (sub_pos.mpr hrx1),
      mul_pos (sub_pos.mpr hrx1) (sub_pos.mpr hrx2)]

end

end MetaMathlibExt
