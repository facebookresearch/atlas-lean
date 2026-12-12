/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Radii of formally differentiated and integrated scalar power series -/

public section

open scoped NNReal ENNReal

namespace FormalMultilinearSeries

variable {𝕂 : Type*} [RCLike 𝕂]

private lemma radius_tail (c : ℕ → 𝕂) :
    (ofScalars 𝕂 (fun n => c (n + 1))).radius = (ofScalars 𝕂 c).radius := by
  rw [← radius_shift (ofScalars 𝕂 c)]
  apply le_antisymm <;> apply radius_le_of_le <;> intro n <;>
    simp only [shift, ContinuousMultilinearMap.curryRight_norm, ofScalars_norm, le_refl]

-- A linear factor does not overcome geometric decay strictly inside the disk.
private lemma radius_linear_weight (c : ℕ → 𝕂) :
    (ofScalars 𝕂 (fun n => ((n + 1 : ℕ) : 𝕂) * c n)).radius = (ofScalars 𝕂 c).radius := by
  apply le_antisymm
  · apply radius_le_of_le
    intro n
    simp only [ofScalars_norm, norm_mul, RCLike.norm_natCast]
    exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast Nat.succ_pos n)
  · refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
    obtain ⟨a, ha, C, hC, hbound⟩ := (ofScalars 𝕂 c).norm_mul_pow_le_mul_pow_of_lt_radius hr
    have hgeom := summable_geometric_of_lt_one ha.1.le ha.2
    have hlin : Summable (fun n : ℕ => (n : ℝ) * a ^ n) := by
      simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
        (by simpa [Real.norm_eq_abs, abs_of_pos ha.1] using ha.2 : ‖a‖ < 1)
    have hmaj : Summable (fun n : ℕ => ((n : ℝ) + 1) * (C * a ^ n)) := by
      simpa only [Pi.add_apply, add_mul, one_mul, mul_add, mul_left_comm, mul_assoc] using
        (hlin.add hgeom).mul_left C
    apply le_radius_of_summable
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ hmaj
    intro n
    simp only [ofScalars_norm, norm_mul, RCLike.norm_natCast, mul_assoc]
    rw [Nat.cast_succ]
    exact mul_le_mul_of_nonneg_left (by simpa only [ofScalars_norm] using hbound n)
      (by positivity : 0 ≤ (n : ℝ) + 1)

/-- **Formal differentiation preserves the convergence radius of a scalar power series.**
For real or complex coefficients $c_n$, the series with coefficients $(n+1)c_{n+1}$ has
the same radius as the series with coefficients $c_n$, even if the radius is zero or infinite.

Source: derived here in connection with Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/),
v6.3, §6.2, Exercise 6.2.19, p. 245, which asks about integration of a real power series. -/
theorem ofScalars_radius_formal_derivative (c : ℕ → 𝕂) :
    (ofScalars 𝕂 (fun n => ((n + 1 : ℕ) : 𝕂) * c (n + 1))).radius = (ofScalars 𝕂 c).radius :=
  (radius_linear_weight _).trans (radius_tail c)

/-- **Termwise integration preserves the convergence radius of a scalar power series.**
Let $c_n$ and $b_n$ be real or complex coefficients such that $b_{n+1}=c_n/(n+1)$ for every
natural $n$. The two series have equal radii, with no condition on the integration constant
$b_0$ or on the value of the radius.

Source: posed as an exercise in Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/),
v6.3, §6.2, Exercise 6.2.19, p. 245, for the real series with zero integration constant.
The free constant and the complex version are derived here. -/
theorem ofScalars_radius_formal_primitive {c b : ℕ → 𝕂}
    (hb : ∀ n, b (n + 1) = c n / ((n + 1 : ℕ) : 𝕂)) :
    (ofScalars 𝕂 b).radius = (ofScalars 𝕂 c).radius := by
  rw [← ofScalars_radius_formal_derivative b]
  congr 2
  funext n
  rw [hb]
  field_simp

end FormalMultilinearSeries
