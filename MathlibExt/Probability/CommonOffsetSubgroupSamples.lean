/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Covariance of shared-offset coset samplers

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, oracle averages, p. 24; §3.5.4, sampled-score variance, pp. 68–69. Vadhan studies oracle
averages and variance expansions. The two structured common-offset sampling rules and overlap
identity are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.CommonOffsetSubgroupSamples
open Finset
variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **Coset sample mean.** From offset $x$ average the score over one full translate
of the subgroup. The only randomized choice in this sampling design is the starting
offset, not the order in which the subgroup elements are read.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, oracle averages, p. 24; §3.5.4, sampled-score variance, pp. 68–69. Vadhan discusses
estimating an oracle average. This sampler reads a complete coset. -/
noncomputable def avg (H : AddSubgroup G) [Fintype H] (f : G → ℝ) (x : G) :=
  (∑ h : H,f (x+h.val))/(Fintype.card H:ℝ)

/-- **Shared-offset product and its common component.** Draw the same uniform
offset for two possibly different subgroups of a finite abelian group. The product
moment of the two coset means equals the product moment after averaging both scores
over both sets of shifts. Each new score is invariant under either subgroup. In
particular for a single centered input, the covariance equals a nonnegative squared
energy, and vanishes exactly when the two-subgroup average vanishes everywhere.
The product sums below omit the common uniform normalizing denominator.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, oracle averages, p. 24; §3.5.4, sampled-score variance, pp. 68–69. Vadhan studies sampled
oracle averages and their variances. The commuting coset sample means and their common-offset
covariance identity are proved here. -/
theorem overlap (H K : AddSubgroup G) [Fintype H] [Fintype K] (f g : G → ℝ) :
    let joint := fun a ↦ avg H (avg K a)
    (∀ a x,avg H (avg K a) x=avg K (avg H a) x) ∧
      (∀ a x (h : H) (k : K),joint a (x+h.val+k.val)=joint a x) ∧
      (∑ x,avg H f x*avg K g x)=(∑ x,joint f x*joint g x) ∧
      (0≤∑ x,avg H f x*avg K f x) ∧
      ((∑ x,avg H f x*avg K f x)=0 ↔ ∀ x,joint f x=0) := by
  classical
  intro joint
  have translate (A : AddSubgroup G) [Fintype A] (a : G → ℝ) x (s : A) :
      avg A a (x+s.val)=avg A a x := by
    dsimp [avg]; congr 1
    have eq := Equiv.sum_comp (Equiv.addLeft s) (fun j : A ↦ a (x+j.val))
    simpa only [Equiv.coe_addLeft,AddSubgroup.coe_add,add_assoc] using eq
  have idem (A : AddSubgroup G) [Fintype A] (a : G → ℝ) : avg A (avg A a)=avg A a := by
    funext x; change (∑ h : A,avg A a (x+h.val))/(Fintype.card A:ℝ)=avg A a x
    simp_rw [translate]; rw [sum_const,card_univ,nsmul_eq_mul]; field_simp
  have commute (a : G → ℝ) x : avg H (avg K a) x=avg K (avg H a) x := by
    dsimp only [avg]; simp_rw [← sum_div]; rw [div_div,div_div,mul_comm (Fintype.card K:ℝ),sum_comm]
    congr 1; apply sum_congr rfl; intro k _; apply sum_congr rfl; intro h _; rw [add_right_comm]
  have adjoint (A : AddSubgroup G) [Fintype A] (a b : G → ℝ) :
      (∑ x,avg A a x*b x)=∑ x,a x*avg A b x := by
    dsimp only [avg]; simp_rw [div_mul_eq_mul_div,mul_div_assoc',sum_mul,mul_sum,← sum_div]; congr 1
    rw [sum_comm]; rw [sum_comm (f := fun x (h : A) ↦ a x*b (x+h.val))]
    have reindex (h : A) : (∑ x,a (x+h.val)*b x)=∑ y,a y*b (y+(-h).val) := by
      have eq := Equiv.sum_comp (Equiv.addRight h.val) (fun y ↦ a y*b (y+(-h).val))
      simpa [add_assoc] using eq
    simp_rw [reindex]; exact Equiv.sum_comp (Equiv.neg A) (fun h ↦ ∑ y,a y*b (y+h.val))
  have prod (a b : G → ℝ) : (∑ x,avg H a x*avg K b x)=∑ x,joint a x*joint b x := by
    rw [adjoint]; dsimp only [joint]; rw [adjoint H]; rw [idem]
    have eq : avg K (avg H (avg K b))=avg H (avg K b) := by
      funext x; rw [← commute,idem]
    rw [adjoint K,eq]
  refine ⟨commute,?_,prod f g,?_,?_⟩
  · intro a x h k; dsimp only [joint]; rw [commute,translate,← commute,translate]
  · rw [prod]; exact sum_nonneg fun _ _ ↦ mul_self_nonneg _
  · rw [prod,sum_eq_zero_iff_of_nonneg (fun x _ ↦ mul_self_nonneg (joint f x))]; simp

end MathlibExt.Probability.CommonOffsetSubgroupSamples
