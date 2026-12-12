/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Unrefreshed mask overlaps in product walks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition rows, pp. 35–36; §4.3.2.2, tensor walks, pp. 107–108. Vadhan treats
simultaneous product steps. This overlap identity is for arbitrary exogenously chosen refresh
schedules and nonuniform product targets, not a spectral decomposition of a particular scan
kernel.
-/

@[expose] public section
namespace MathlibExt.Probability.RefreshMaskOverlapDistance
open Finset
variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

/-- **Density factor of a frozen coordinate.** Against the reference row $p_i$, an
untouched coordinate has likelihood ratio $1/p_i(a_i)$ at its starting symbol and zero
elsewhere. A refreshed coordinate contributes one. The mask lists the untouched coordinates.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition rows, pp. 35–36; §4.3.2.2, tensor walks, pp. 107–108. Vadhan gives
walk transitions on products. These are likelihood factors for partial resampling from a
nonuniform product law. -/
noncomputable def factor (p : I → A → ℝ) (a : I → A) (S : Finset I) (i : I) (v : A) :=
  if i ∈ S then (if v=a i then 1/p i v else 0) else 1

/-- **Endpoint likelihood after a random refresh schedule.** Conditional on its untouched
set, every other coordinate has been independently redrawn from its reference row. Average
the product likelihood over exogenous mask weights, allowing arbitrary dependence among
survival of different coordinates. A data-dependent choice of mask need not obey this law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition rows, pp. 35–36; §4.3.2.2, tensor walks, pp. 107–108. The source
describes simultaneous product transitions. This mixture instead keeps a random subset of
coordinates at deterministic starting values. -/
noncomputable def density (p : I → A → ℝ) (a : I → A) (w : Finset I → ℝ) (x : I → A) :=
  ∑ S,w S*∏ i,factor p a S i (x i)

/-- **Two-mask formula for the chi-square excess.** With finite alphabets, normalized
positive reference rows and normalized mask weights, the reference expectation of the squared
likelihood minus one equals an average over two independent masks, minus one. Each coordinate
untouched in both contributes its initial inverse reference probability; all others contribute
one. Thus nonuniform reference atoms retain their own penalties. With nonnegative mask weights
the density is a probability likelihood and this excess is the usual chi-square divergence.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition rows, pp. 35–36; §4.3.2.2, tensor walks, pp. 107–108. Vadhan
discusses product walks and quadratic distances to uniform. The overlap formula here allows an
arbitrary finite mask schedule and nonuniform reference rows. -/
theorem overlap (p : I → A → ℝ) (a : I → A) (w : Finset I → ℝ)
    (hp : ∀ i v, 0 < p i v) (rows : ∀ i, (∑ v, p i v) = 1) (sw : ∑ S, w S = 1) :
    let ref := fun x : I → A ↦ ∏ i,p i (x i)
    (∑ x,ref x*density p a w x)=1 ∧
      (∑ x,ref x*(density p a w x)^2)-1=
        (∑ S,∑ T,(w S*w T)*(∏ i ∈ S ∩ T,1/p i (a i)))-1 := by
  classical
  intro ref
  have first S i : (∑ v,p i v*factor p a S i v)=1 := by
    by_cases m : i ∈ S
    · simp [factor,m,mul_ite,(hp _ _).ne']
    · simp [factor,m,rows]
  have both S T i : (∑ v,p i v*factor p a S i v*factor p a T i v)=
      if i ∈ S ∩ T then 1/p i (a i) else 1 := by
    by_cases m : i ∈ S <;> by_cases n : i ∈ T <;>
      simp [factor,m,n,mul_ite,ite_mul,(hp _ _).ne',rows]
  have f S : (∑ x : I → A,ref x*(∏ i,factor p a S i (x i)))=1 := by
    simp only [ref,← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i (v : A) ↦ p i v*factor p a S i v)]
    simp_rw [first,prod_const_one]
  have b S T : (∑ x : I → A,(ref x*(∏ i,factor p a S i (x i)))*(∏ i,factor p a T i (x i)))=
      ∏ i ∈ S ∩ T,1/p i (a i) := by
    simp only [ref,← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i (v : A) ↦ p i v*factor p a S i v*factor p a T i v)]
    simp_rw [both]; rw [← prod_filter,filter_mem_eq_inter,univ_inter]
  constructor
  · unfold density; simp_rw [mul_sum]; rw [sum_comm];
    simp_rw [mul_left_comm (ref _) (w _) _,← mul_sum,f,mul_one,sw]
  · congr 1; unfold density; simp_rw [sq,sum_mul,mul_sum]; rw [sum_comm]
    apply sum_congr rfl; intro S _
    rw [sum_comm]; apply sum_congr rfl; intro T _; rw [← b,mul_sum]
    apply sum_congr rfl; intro x _; ring

end MathlibExt.Probability.RefreshMaskOverlapDistance
