/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic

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

/-- **Formal differentiation preserves the convergence radius of a scalar power series.**
For real or complex coefficients $c_n$, the series with coefficients $(n+1)c_{n+1}$ has
the same radius as the series with coefficients $c_n$, even if the radius is zero or infinite.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/), v6.3, §6.2, Corollary
6.2.13, p. 242, states the radius equality for a real series with positive radius, including
infinite radius. The complex case and the zero-radius case are derived here. -/
theorem ofScalars_radius_formal_derivative (c : ℕ → 𝕂) :
    (ofScalars 𝕂 (fun n => ((n + 1 : ℕ) : 𝕂) * c (n + 1))).radius = (ofScalars 𝕂 c).radius := by
  let p := ofScalars 𝕂 c
  apply le_antisymm
  · rw [← radius_tail c]
    apply radius_le_of_le
    intro n
    simp only [ofScalars_norm, norm_mul, RCLike.norm_natCast]
    exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast Nat.succ_pos n)
  · refine p.radius_le_radius_derivSeries.trans (radius_le_of_le fun n ↦ ?_)
    have h := (p.derivSeries.coeff n).le_opNorm (1 : 𝕂)
    simpa only [norm_apply_eq_norm_coef, coeff_ofScalars, derivSeries_coeff_one,
      nsmul_eq_mul, norm_one, mul_one, p] using h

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
