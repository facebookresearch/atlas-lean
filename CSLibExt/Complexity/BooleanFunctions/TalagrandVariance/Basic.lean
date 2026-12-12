/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Hypercontractivity.BonamiTensorize

/-!
# The discrete derivative and the coordinate split of the variance

For `f : {-1, 1}ⁿ → ℝ`, the discrete derivative `Dᵢf` pins coordinate `i`, while the coordinate
Laplacian `Lᵢf(x) = (f x - f x^{⊕i}) / 2` of `MathlibExt.Analysis.Fourier.BooleanCubeInfluence`
compares `x` with its flip. The two agree up to the sign `xᵢ`, so they have the same uniform
`L^p` norms. The variance splits over coordinates as
`Var[f] = ∑ᵢ ∑_{S ≠ ∅} (Lᵢf)^(S)² / |S|`.

## Main definitions

* `Cslib.TalagrandVarianceWanted.discreteDeriv`: the discrete derivative `Dᵢf`.

## Main results

* `Cslib.TalagrandVariance.bnt_qnorm_discreteDeriv`: `‖Dᵢf‖_p = ‖Lᵢf‖_p`.
* `Cslib.TalagrandVariance.boolVariance_eq_sum_coord`: the coordinate split of the variance.
-/

@[expose] public section

namespace Cslib.TalagrandVarianceWanted

open BooleanCube

/-- **Discrete derivative on the Boolean cube.** For a real-valued function `f`
on the Boolean cube `{-1, 1}ⁿ` and a coordinate `i`, the discrete derivative is
`Dᵢf(x) = (f(x_{i ↦ true}) - f(x_{i ↦ false})) / 2`, where `x_{i ↦ b}` is `x`
with its `i`-th coordinate set to `b`. This is the discrete derivative `Dᵢf`
of R. O'Donnell, *Analysis of Boolean Functions* (2014). -/
noncomputable def discreteDeriv {n : ℕ} (f : BoolCube n → ℝ) (i : Fin n) :
    BoolCube n → ℝ :=
  fun x => (f (Function.update x i true) - f (Function.update x i false)) / 2

end Cslib.TalagrandVarianceWanted

namespace Cslib.TalagrandVariance

open BooleanCube StatMech.Probability Cslib.TalagrandVarianceWanted
open scoped BigOperators

variable {n : ℕ}

/-- The discrete derivative and the coordinate Laplacian agree up to sign:
`|Dᵢf(x)| = |(f x - f x^{⊕i}) / 2|`. -/
theorem abs_discreteDeriv (f : BoolCube n → ℝ) (i : Fin n) (x : BoolCube n) :
    |discreteDeriv f i x| = |(f x - f (flipCoord x i)) / 2| := by
  unfold discreteDeriv flipCoord
  cases hx : x i
  · rw [show Function.update x i false = x by rw [← hx, Function.update_eq_self],
      Bool.not_false, abs_div, abs_div, abs_sub_comm]
  · rw [show Function.update x i true = x by rw [← hx, Function.update_eq_self],
      Bool.not_true]

/-- The discrete derivative has the uniform `L^p` norms of the coordinate Laplacian. -/
theorem bnt_qnorm_discreteDeriv (p : ℝ) (f : BoolCube n → ℝ) (i : Fin n) :
    bnt_qnorm p (discreteDeriv f i) = bnt_qnorm p (fun x => (f x - f (flipCoord x i)) / 2) := by
  unfold bnt_qnorm bnt_qnormPow bnt_uexp
  simp_rw [abs_discreteDeriv]

/-- **Coordinate split of the variance.** `Var[f] = ∑ᵢ ∑_{S ≠ ∅} (Lᵢf)^(S)² / |S|`, where
`Lᵢf(x) = (f x - f x^{⊕i}) / 2`. -/
theorem boolVariance_eq_sum_coord (f : BoolCube n → ℝ) :
    boolVariance f = ∑ i, ∑ S with S.Nonempty,
      boolFourierCoeff n (fun x => (f x - f (flipCoord x i)) / 2) S ^ 2 / (S.card : ℝ) := by
  rw [boolVariance_eq_sum_sq]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hS' : (S.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr (Finset.mem_filter.mp hS).2).ne'
  simp only [boolFourierCoeff_derivative, ite_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, ite_div, zero_div]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  field_simp

end Cslib.TalagrandVariance
