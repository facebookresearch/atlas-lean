/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Variance and pairing for randomized two-arm contrasts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, bounded oracle sampling, p. 24; §3.5.4, pairwise-independent variance, pp. 68–69. Vadhan
expands variances of sampled scores. The opposite-arm pairing design and its ordering rule are
proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.PairedArmContrastDesign
open Finset
variable {I U : Type*} [Fintype I] [Fintype U]

/-- **Observed paired contrast.** In a pair from opposite banks, a plus sign assigns
the first subject to treatment and the second to control; a minus sign reverses the
assignment. The contribution is the observed treated minus observed control score.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, bounded oracle sampling, p. 24; §3.5.4, pairwise-independent variance, pp. 68–69. Vadhan
discusses finite oracle sampling. Here a paired random assignment determines which score is read
on each subject. -/
noncomputable def contrast (a₁ a₀ b₁ b₀ : I → ℝ) (σ : Equiv.Perm I) (z : I → ℝ) :=
  ∑ i,((1+z i)*(a₁ i-b₀ (σ i))+(1-z i)*(b₁ (σ i)-a₀ i))/2

/-- **Risk and optimal matching of paired opposite-arm assignments.** For two
finite banks with two potential scores per subject, pair the banks by any permutation.
Use centered signs with unit second moments and zero pair moments. The unscaled contrast
has mean half the population treatment-effect total. Four times its mean-square error
about that mean is the sum of squared within-pair differences of the *sums* of the two
potential scores. If the two banks are indexed in concordant order of these sums, the
identity matching minimizes risk; all minimizing permutations are exactly those that
preserve concordance, including ties. Actual two-arm assignments use fair sign values.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, bounded oracle sampling, p. 24; §3.5.4, pairwise-independent variance, pp. 68–69. Vadhan
computes variance for sampled scores under pairwise independence. The paired contrast and its
matching criterion are proved here. -/
theorem design [DecidableEq I] (a₁ a₀ b₁ b₀ : I → ℝ) (p : U → ℝ) (z : U → I → ℝ)
    (mass : (∑ u, p u) = 1) (center : ∀ i, (∑ u, p u * z u i) = 0)
    (orth : ∀ i j, (∑ u, p u * (z u i * z u j)) = if i = j then 1 else 0) :
    let A := fun i ↦ a₁ i+a₀ i; let B := fun i ↦ b₁ i+b₀ i
    let T := (∑ i,((a₁ i-a₀ i)+(b₁ i-b₀ i)))/2
    let risk := fun σ ↦ ∑ u,p u*(contrast a₁ a₀ b₁ b₀ σ (z u)-T)^2
    (∀ σ,(∑ u,p u*contrast a₁ a₀ b₁ b₀ σ (z u))=T ∧
      4*risk σ=∑ i,(A i-B (σ i))^2) ∧
      (Monovary A B → ∀ σ,risk (Equiv.refl I)≤risk σ ∧
        (risk (Equiv.refl I)=risk σ ↔ Monovary A (B ∘ σ))) := by
  classical
  intro A B T risk
  have moments σ : (∑ u,p u*contrast a₁ a₀ b₁ b₀ σ (z u))=T ∧ 4*risk σ=∑ i,(A i-B (σ i))^2 := by
    let d := fun i ↦ A i-B (σ i)
    let Y := fun u ↦ ∑ i,d i*z u i
    have split u : contrast a₁ a₀ b₁ b₀ σ (z u)=T+Y u/2 := by
      have cell i : (1+z u i)*(a₁ i-b₀ (σ i))+(1-z u i)*(b₁ (σ i)-a₀ i)=
          (a₁ i-a₀ i)+(b₁ (σ i)-b₀ (σ i))+d i*z u i := by dsimp [d,A,B]; ring
      dsimp only [contrast,T,Y]; simp_rw [cell,← sum_div,sum_add_distrib]
      rw [Equiv.sum_comp σ (fun i ↦ b₁ i-b₀ i)]; ring
    have zero : (∑ u,p u*Y u)=0 := by
      dsimp only [Y]; simp_rw [mul_sum]; rw [sum_comm]; apply sum_eq_zero; intro i _
      have cell u : p u*(d i*z u i)=d i*(p u*z u i) := by ring
      simp_rw [cell,← mul_sum,center,mul_zero]
    have square : (∑ u,p u*(Y u)^2)=∑ i,(d i)^2 := by
      dsimp only [Y]; simp_rw [sq,sum_mul,mul_sum]; rw [sum_comm]
      apply sum_congr rfl; intro i _; rw [sum_comm]
      have cell j u : p u*(d i*z u i*(d j*z u j))=(d i*d j)*(p u*(z u i*z u j)) := by ring
      simp_rw [cell,← mul_sum,orth]; simp [mul_ite]
    constructor
    · simp_rw [split,mul_add,mul_div_assoc',sum_add_distrib,← sum_mul,← sum_div,mass,zero]; ring
    · have cell u : 4*(p u*(contrast a₁ a₀ b₁ b₀ σ (z u)-T)^2)=p u*(Y u)^2 := by rw [split]; ring
      dsimp only [risk]; rw [mul_sum]; simp_rw [cell]; exact square
  refine ⟨moments,?_⟩; intro ordered σ
  let prod := fun (e : Equiv.Perm I) ↦ ∑ i,A i*B (e i)
  have gap (e : Equiv.Perm I) : 4*risk e=(∑ i,(A i)^2)+(∑ i,(B i)^2)-2*prod e := by
    rw [(moments e).2]; have cell i : (A i-B (e i))^2=(A i)^2+(B (e i))^2-2*(A i*B (e i)) := by ring
    simp_rw [cell,sum_sub_distrib,sum_add_distrib,← mul_sum]
    rw [Equiv.sum_comp e (fun i ↦ (B i)^2)]
  have le : prod σ≤prod (Equiv.refl I) := ordered.sum_smul_comp_perm_le_sum_smul (σ := σ)
  have equ : prod σ=prod (Equiv.refl I) ↔ Monovary A (B ∘ σ) :=
    ordered.sum_smul_comp_perm_eq_sum_smul_iff (σ := σ)
  exact ⟨by linarith [gap σ,gap (Equiv.refl I)],by
    rw [← equ]; constructor <;> intro h <;> linarith [gap σ,gap (Equiv.refl I)]⟩

end MathlibExt.Probability.PairedArmContrastDesign
