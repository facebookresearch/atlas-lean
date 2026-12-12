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
# Dilution by an unobserved coordinate

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169; §6.2.1, Theorem 6.18 and collision analysis, pp. 179–181. Vadhan
uses statistical and quadratic distances in extraction. This hidden-index product-mixture
calculation is derived here, and does not assert a seeded extractor construction.
-/

@[expose] public section
namespace MathlibExt.Probability.HiddenCoordinateChiSquareDilution
open Finset
variable {I A : Type*} [Fintype I] [Fintype A]

/-- **Product background mass.** All coordinates are independently drawn from the same
finite alphabet law. The theorem uses strictly positive background probabilities so that
the planting law has a likelihood ratio everywhere.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169; §6.2.1, Theorem 6.18 and collision analysis, pp. 179–181. The
book analyzes quadratic deviations of output probabilities. This product reference is local. -/
noncomputable def base (q : A → ℝ) (x : I → A) := ∏ i,q (x i)

/-- **Likelihood after hiding a changed coordinate.** Draw one coordinate according to the
finite weights, change its symbol law by the displayed likelihood ratio, and do not reveal
which coordinate was chosen. Averaging the separate ratios, not their squares, gives the
mixture ratio. The actual mixture mass is this ratio times the background mass.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169; §6.2.1, Theorem 6.18 and collision analysis, pp. 179–181. Vadhan
discloses a seed in strong extraction. This experiment instead conceals a planting index and
compares two product-source laws. -/
noncomputable def ratio (α : I → ℝ) (f : A → ℝ) (x : I → A) := ∑ i,α i*f (x i)

private theorem factor [DecidableEq I] (q : A → ℝ) (g : I → A → ℝ) :
    (∑ x : I → A, base q x*(∏ i,g i (x i))) = ∏ i, ∑ a,q a*g i a := by
  classical
  simp only [base,← prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : I ↦ A) (fun i a ↦ q a*g i a)).symm

/-- **Exact chi-square dilution.** For a finite product background with unit mass per
coordinate and a mean-one symbol likelihood, the chi-square divergence after planting one
hidden coordinate is the symbol chi-square divergence times the sum of squared index weights.
A uniform hidden location among $n>0$ positions therefore divides the original divergence
by $n$. The identities only require normalization algebraically; the law interpretation
requires nonnegative background, index weights and likelihood values. For positive background
and a desired symbol law $p$, take the likelihood $p/q$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169; §6.2.1, Theorem 6.18 and collision analysis, pp. 179–181. The
book relates quadratic distance to extraction. This exact factorization for a one-coordinate
change with an unobserved index is derived here. -/
theorem dilution [DecidableEq I] (q f : A → ℝ) (α : I → ℝ) (unit : ∑ a, q a = 1)
    (mean : (∑ a, q a * f a) = 1) (index : ∑ i, α i = 1) :
    (∑ x : I → A,base q x*(ratio α f x-1)^2) = (∑ i,α i^2)*(∑ a,q a*(f a-1)^2) := by
  classical
  let t := fun a ↦ f a-1
  have zero : (∑ a,q a*t a)=0 := by simp only [t,mul_sub,mul_one,sum_sub_distrib,unit,mean,sub_self]
  have cent x : ratio α f x-1=∑ i,α i*t (x i) := by
    simp only [ratio,t,mul_sub,mul_one,sum_sub_distrib,index]
  have cov (i j : I) : (∑ x : I → A,base q x*(t (x i)*t (x j))) =
      if i=j then ∑ a,q a*t a^2 else 0 := by
    let g := fun k a ↦ (if k=i then t a else 1)*(if k=j then t a else 1)
    have ex (x : I → A) : (∏ k,g k (x k))=t (x i)*t (x j) := by
      dsimp only [g]; rw [prod_mul_distrib]; simp
    have h := factor q g; simp_rw [ex] at h; rw [h]
    by_cases e : i=j
    · subst j; rw [ite_eq_left rfl]
      apply Eq.trans (prod_congr rfl (fun k _ ↦ show (∑ a,q a*g k a) =
        (if k=i then ∑ a,q a*t a^2 else 1) by by_cases h : k=i <;> simp [g,h,unit,sq]))
      simp
    · rw [ite_eq_right e]; apply prod_eq_zero (mem_univ i); simpa [g,e] using zero
  simp_rw [cent,sq,sum_mul_sum]; have row (x : I → A) :
      (∑ i, ∑ j,base q x*(α i*t (x i)*(α j*t (x j)))) =
        ∑ i, ∑ j,(α i*α j)*(base q x*(t (x i)*t (x j))) := by
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
  simp_rw [mul_sum,row]; rw [sum_comm]; apply Eq.trans (sum_congr rfl fun i _ ↦ sum_comm ..)
  simp_rw [← mul_sum,cov,mul_ite,mul_zero]; simp [t,sq]

/-- **Optimal hiding weights.** For a nonempty finite set of positions and real weights
summing to one, the sum of squared weights exceeds the uniform value by exactly their
squared deviation from uniform. Equal weights alone attain the minimum. If the planted law
equals the reference then all choices have zero divergence despite this weight criterion.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169; §6.2.1, Theorem 6.18 and collision analysis, pp. 179–181. The
source uses a quadratic estimate for statistical distance. The index-weight optimization for the
hidden change is local. -/
theorem uniform [Nonempty I] (α : I → ℝ) (unit : ∑ i, α i = 1) :
    let n : ℝ := Fintype.card I
    (∑ i,α i^2)-1/n = ∑ i,(α i-1/n)^2 ∧ ((∑ i,α i^2)=1/n ↔ ∀ i,α i=1/n) := by
  intro n; have ne : n ≠ 0 := by dsimp [n]; exact_mod_cast Fintype.card_ne_zero
  have e : (∑ i,(α i-1/n)^2) = (∑ i,α i^2)-1/n := by
    have term i : (α i-1/n)^2 = α i^2 - α i*(2/n) + (1/n)^2 := by ring
    simp_rw [term,sum_add_distrib,sum_sub_distrib,← sum_mul,unit,one_mul]
    rw [sum_const,nsmul_eq_mul]; change _ - 2/n + n*(1/n)^2 = _; field_simp; ring
  refine ⟨e.symm,?_⟩; constructor
  · intro eq i; have z := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (α i-1/n))).mp
      (show ∑ i,(α i-1/n)^2=0 by linarith) i (mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp z)
  · intro eq; have z : (∑ i,(α i-1/n)^2)=0 := sum_eq_zero fun i _ ↦ by rw [eq]; ring
    linarith

end MathlibExt.Probability.HiddenCoordinateChiSquareDilution
