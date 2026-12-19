/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Mean-square risk of averaging samplers

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29 and Theorem 3.30, p. 71. Vadhan defines a one-sided tail requirement for
bounded real tests and constructs a pairwise independent sampler. The quadratic-risk identity and
Boolean extremizer here concern a different loss.
-/

@[expose] public section
namespace MathlibExt.Probability.SamplerRiskCutIdentity
open Finset
variable {R I : Type*} [Fintype R] [Fintype I] [DecidableEq I]

/-- **Weighted squared integration risk.** For finite seeds and population, real seed weights
$p$, rows $d_r$ supplied as data and a test $f$, the sum over seeds of $p_r$ times the square
of $\sum_i d_{r,i} f_i$. When $p$ is nonnegative with total mass one and each row is a seed's
empirical weights minus the target weights, this is the expected squared error on $f$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29 and Theorem 3.30, p. 71. The book defines a tail guarantee. The
expectation of squared error is the loss studied here. -/
noncomputable def risk (p : R → ℝ) (d : R → I → ℝ) (f : I → ℝ) :=
  ∑ r, p r * (∑ i, d r i * f i)^2

/-- **Gram entry of two sampling-error coordinates.** For real seed weights $p$ and rows $d_r$,
the sum over seeds of $p_r\,d_{r,i}\,d_{r,j}$. When $p$ is nonnegative with total mass one
this is the expected product of the two errors; the rows need not have mean zero over seeds.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29 and Theorem 3.30, p. 71. The source's sampler need not be expressed as
this Gram matrix; this notation is defined here. -/
noncomputable def gram (p : R → ℝ) (d : R → I → ℝ) (i j : I) := ∑ r, p r*d r i*d r j

private def bit (S : Finset I) (i : I) : ℝ := if i ∈ S then 1 else 0

/-- **Risk of an indicator is a cut sum.** Assume each row sums to zero over the finite
population, as it does for the difference of two probability weight vectors. Then for any
real seed weights, possibly signed, the weighted risk of the indicator of a set $S$ equals
minus the sum of the Gram entries with $i\in S$ and $j\notin S$. No seed-unbiasedness or
independence between sampled sites is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29 and Theorem 3.30, p. 71. The book considers Boolean sampler tests. This
exact quadratic-loss identity for signed rows is derived here. -/
theorem cut (p : R → ℝ) (d : R → I → ℝ) (h : ∀ r, ∑ i, d r i = 0) (S : Finset I) :
    risk p d (fun i ↦ if i ∈ S then 1 else 0) = -∑ i ∈ S, ∑ j ∈ Sᶜ, gram p d i j := by
  unfold risk gram
  have act r : ∑ i, d r i * (if i ∈ S then (1:ℝ) else 0) = ∑ i ∈ S, d r i := by simp [mul_ite]
  have comp r : ∑ j ∈ Sᶜ, d r j = - ∑ i ∈ S, d r i := by
    have e := sum_add_sum_compl S (d r); rw [h] at e; linarith
  simp_rw [act]; conv_rhs => enter [1,2,i]; rw [sum_comm]
  rw [sum_comm,← sum_neg_distrib]; apply sum_congr rfl; intro r _
  simp_rw [← mul_sum,comp];
  rw [← sum_mul,← mul_sum]; ring

private lemma endpoint (p : R → ℝ) (hp : ∀ r, 0 ≤ p r) (d : R → I → ℝ)
    (f : I → ℝ) (i : I) (h : f i ∈ Set.Icc 0 1) :
    ∃ b ∈ ({0,1} : Finset ℝ), risk p d f ≤ risk p d (Function.update f i b) := by
  classical
  let low := Function.update f i 0; let high := Function.update f i 1
  have lin (r : R) : (∑ j, d r j*f j) =
      (1-f i)*(∑ j, d r j*low j) + f i*(∑ j, d r j*high j) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]; apply sum_congr rfl; intro j _
    by_cases e : j=i <;> simp [low,high,e] <;> ring
  have sq (u v t : ℝ) (ht : t ∈ Set.Icc 0 1) : ((1-t)*u+t*v)^2 ≤ (1-t)*u^2+t*v^2 := by
    nlinarith [mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg (u-v))]
  have mid : risk p d f ≤ (1-f i)*risk p d low + f i*risk p d high := by
    unfold risk; rw [mul_sum,mul_sum,← sum_add_distrib]; apply sum_le_sum; intro r _
    have e := mul_le_mul_of_nonneg_left (sq (∑ j, d r j*low j) (∑ j, d r j*high j) _ h) (hp r)
    rw [lin r]; nlinarith only [e]
  by_cases H : risk p d low ≤ risk p d high
  · refine ⟨1,by simp,?_⟩; change _ ≤ risk p d high
    nlinarith [mul_le_mul_of_nonneg_left H (sub_nonneg.mpr h.2)]
  · refine ⟨0,by simp,?_⟩; change _ ≤ risk p d low
    nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge H) h.1]

/-- **Boolean tests attain worst squared error.** On a finite population and finite seed
space with nonnegative seed weights, each real test taking values in $[0,1]$ has an indicator
test of at least the same risk. Thus the largest Boolean risk is already the worst risk over
the whole unit cube. The input rows can be biased and need not have zero sum for this part.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29 and Theorem 3.30, p. 71. Definition 3.29 distinguishes real and Boolean
tail tests. The extremal equivalence proved here is for squared error only. -/
theorem boolean (p : R → ℝ) (hp : ∀ r, 0 ≤ p r) (d : R → I → ℝ) (f : I → ℝ)
    (hf : ∀ i, f i ∈ Set.Icc 0 1) :
    ∃ S : Finset I, risk p d f ≤ risk p d (fun i ↦ if i ∈ S then 1 else 0) := by
  classical
  have go (T : Finset I) : ∃ g : I → ℝ, risk p d f ≤ risk p d g ∧
      (∀ i, g i ∈ Set.Icc 0 1) ∧ ∀ i ∈ T, g i = 0 ∨ g i = 1 := by
    induction T using Finset.induction_on with
    | empty => exact ⟨f,le_rfl,hf,by simp⟩
    | @insert i T hi ih =>
      obtain ⟨g,lg,hg,hT⟩ := ih; obtain ⟨b,hb,lb⟩ := endpoint p hp d g i (hg i)
      simp only [mem_insert,mem_singleton] at hb
      refine ⟨Function.update g i b,lg.trans lb,?_,?_⟩
      · intro j; by_cases e : j=i
        · subst j; rcases hb with rfl|rfl <;> simp [Set.mem_Icc]
        · simpa [Function.update_apply,e] using hg j
      · intro j hj; rcases mem_insert.mp hj with rfl|hj
        · simpa using hb
        · simpa [Function.update_apply,ne_of_mem_of_not_mem hj hi] using hT j hj
  obtain ⟨g,hg,_,h⟩ := go univ; refine ⟨univ.filter (fun i ↦ g i = 1),?_⟩
  have eq : g = fun i ↦ if i ∈ univ.filter (fun j ↦ g j = 1) then 1 else 0 := by
    funext i; rcases h i (mem_univ i) with hz|ho <;> simp [*]
  exact eq ▸ hg

end MathlibExt.Probability.SamplerRiskCutIdentity
