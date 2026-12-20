/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Bias of self-normalized binary sample means

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, second moments, pp. 68–69.
Vadhan estimates a mean by the plain average of random samples (p. 24) and bounds the error of
such averages through second moments (pp. 68–69); the book is cited as background only.
The reweighted ratio, its exact bias identity, the equality case and the variance bound are
derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.SelfNormalizedBinarySampleBias
open Finset

/-- **A reweighted binary mean.** Give a success weight $a$ and a failure weight $b$.
The reported fraction of total weight on successes is the weighted success mass divided
by the sum of the success and failure masses. Positive weights keep the denominator nonzero
on the entire unit interval.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, second moments, pp. 68–69.
Vadhan asks for an estimate of an oracle mean; the book is cited as background only. This
reweighted mean is defined here: the source does not define it. -/
noncomputable def ratio (a b x : ℝ) := a*x/(b+(a-b)*x)

/-- **Exact signed bias and its equality case.** Let a random empirical proportion
on a finite probability space take values in $[0,1]$ with mean $p$. For positive weights
$a,b$, the true reweighted mean minus the expected self-normalized estimate is a constant
times a weighted squared error. The multiplier has the sign of $a-b$. The estimate is
unbiased exactly when the weights agree or the proportion is constant on positive-mass
samples. The absolute bias is controlled by the variance divided by the smaller weight,
with the displayed normalization. No iid hypothesis is needed after specifying this law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, second moments, pp. 68–69.
Vadhan controls sample-average error by second moments; the book is cited as background only.
The exact bias identity, its equality case and the variance bound are derived here. -/
theorem signedBias {I : Type*} [Fintype I] (q x : I → ℝ) (nn : ∀ i, 0 ≤ q i)
    (norm : ∑ i, q i = 1) (unit : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (p a b : ℝ)
    (mean : ∑ i, q i * x i = p) (pa : 0 < a) (pb : 0 < b) :
    let den := fun z ↦ b+(a-b)*z; let L := a*b*(a-b)/(den p)^2
    let bias := ratio a b p-(∑ i,q i*ratio a b (x i))
    bias=L*(∑ i,q i*((x i-p)^2/den (x i))) ∧
      (bias=0 ↔ a=b ∨ ∀ i,0<q i → x i=p) ∧
      |bias| ≤ |L| * (∑ i,q i*(x i-p)^2)/min a b := by
  classical
  intro den L bias
  have lower z (z0 : 0 ≤ z) (z1 : z ≤ 1) : min a b ≤ den z := by
    dsimp [den]; rcases le_total a b with h|h
    · rw [min_eq_left h]; nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr z1)]
    · rw [min_eq_right h]; nlinarith [mul_nonneg (sub_nonneg.mpr h) z0]
  have minpos := lt_min pa pb
  have xp i := lower _ (unit i).1 (unit i).2
  have pp : 0 ≤ p := mean ▸ sum_nonneg (fun i _ ↦ mul_nonneg (nn i) (unit i).1)
  have pu : p ≤ 1 := by rw [← mean]; apply le_trans _ norm.le; apply sum_le_sum; intro i _
                        exact mul_le_of_le_one_right (nn i) (unit i).2
  have dp := lt_of_lt_of_le minpos (lower p pp pu)
  have dx i := lt_of_lt_of_le minpos (xp i)
  let slope := a*b/(den p)^2
  have tangent i : ratio a b p+slope*(x i-p)-ratio a b (x i)=L*((x i-p)^2/den (x i)) := by
    change a*p/den p+(a*b/(den p)^2)*(x i-p)-a*x i/den (x i)=
      (a*b*(a-b)/(den p)^2)*((x i-p)^2/den (x i))
    field_simp [(dx i).ne',dp.ne']; dsimp [den]; ring
  have identity : bias=L*(∑ i,q i*((x i-p)^2/den (x i))) := by
    have eq := sum_congr (s₁ := univ) rfl (fun i _ ↦ congrArg (q i*·) (tangent i))
    simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,mul_left_comm (q _) slope _,
      mul_left_comm (q _) L _,← mul_sum,← sum_mul,norm,one_mul] at eq
    simpa only [bias,mean,sub_self,add_zero] using eq
  have non i : 0 ≤ q i*((x i-p)^2/den (x i)) :=
    mul_nonneg (nn i) (div_nonneg (sq_nonneg _) (dx i).le)
  have sums := sum_nonneg (s := univ) (fun i _ ↦ non i)
  refine ⟨identity,?_,?_⟩
  · rw [identity,mul_eq_zero]
    have scalar : L=0 ↔ a=b := by simp [L,pa.ne',pb.ne',dp.ne',sub_eq_zero]
    rw [scalar]; apply or_congr_right; constructor
    · intro z i hi; have atI := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ non i)).mp z i (mem_univ _)
      rcases mul_eq_zero.mp atI with no|eq; · exact (hi.ne' no).elim
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp eq).resolve_right (dx i).ne'))
    · intro h; apply sum_eq_zero; intro i _; by_cases zero : q i=0; · simp [zero]
      simp [h i (lt_of_le_of_ne (nn i) (Ne.symm zero))]
  · rw [identity,abs_mul,abs_of_nonneg sums,mul_div_assoc,Finset.sum_div]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply sum_le_sum; intro i _; rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (mul_nonneg (nn i) (sq_nonneg _)) minpos (xp i)

end MathlibExt.Probability.SelfNormalizedBinarySampleBias
