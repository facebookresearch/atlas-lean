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

/-- **Density factor of a frozen coordinate.** For a mask $S$ of untouched coordinates, the
totalised factor at coordinate $i$ and symbol $v$ is $1/p_i(v)$ (zero if $p_i(v)=0$) when $i\in S$
and $v=a_i$, zero when $i\in S$ and $v\ne a_i$, and one when $i\notin S$. When $p_i(a_i)>0$ it is
the likelihood ratio, against the row $p_i$, of keeping coordinate $i$ at $a_i$ (for $i\in S$) or
of redrawing it from $p_i$ (for $i\notin S$).

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition rows, pp. 35–36; §4.3.2.2, tensor walks, pp. 107–108. Vadhan gives
walk transitions on products. For positive starting atoms these are likelihood factors for
partial resampling from a nonuniform product law. -/
noncomputable def factor (p : I → A → ℝ) (a : I → A) (S : Finset I) (i : I) (v : A) :=
  if i ∈ S then (if v=a i then 1/p i v else 0) else 1

/-- **Endpoint likelihood after a random refresh schedule.** For real mask weights $w$, the
density at $x$ is the weighted sum over masks $S$ of $w(S)\prod_i \mathrm{factor}(S,i,x_i)$.
When every row $p_i$ is a positive probability vector and the weights are nonnegative and sum
to one, it is the likelihood ratio, against the product law $\prod_i p_i$, of the law obtained by
drawing a mask $S$ with probability $w(S)$, keeping the coordinates in $S$ at their starting
values and redrawing every other coordinate independently from its row; the weights may make
the survival of different coordinates dependent.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition rows, pp. 35–36; §4.3.2.2, tensor walks, pp. 107–108. The source
describes simultaneous product transitions. This mixture instead keeps a random subset of
coordinates at deterministic starting values. -/
noncomputable def density (p : I → A → ℝ) (a : I → A) (w : Finset I → ℝ) (x : I → A) :=
  ∑ S,w S*∏ i,factor p a S i (x i)

/-- **Two-mask formula for the chi-square excess.** Let the alphabets be finite, let every row
$p_i$ be positive with sum one, and let the mask weights $w$ be real numbers (signs allowed)
summing to one. Write $\mathrm{ref}(x)=\prod_i p_i(x_i)$. Then the reference mean
$\sum_x \mathrm{ref}(x)\,\mathrm{density}(x)$ equals one, and
$\sum_x \mathrm{ref}(x)\,\mathrm{density}(x)^2-1$ equals
$\sum_S\sum_T w(S)w(T)\prod_{i\in S\cap T}1/p_i(a_i)-1$. When the weights are also nonnegative,
the double sum is the mean over two independent masks drawn from $w$, and the left side is the
chi-square divergence of the refreshed law from the product law.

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
