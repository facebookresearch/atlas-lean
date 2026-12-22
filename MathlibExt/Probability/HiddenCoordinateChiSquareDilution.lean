/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import MathlibExt.Probability.FiniteStatisticalDistance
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
open Finset MathlibExt.Probability.FiniteStatisticalDistance
variable {I A : Type*} [Fintype I] [Fintype A]

/-- **Likelihood after hiding a changed coordinate.** For index weights `α` and a symbol
likelihood `f`, the value at a tuple `x` is `∑ i, α i * f (x i)`. Read as a law: one coordinate
is chosen according to `α`, its symbol law is multiplied by `f`, and the chosen index is not
revealed; the mass of this mixture of product laws is the ratio times the product reference
mass `productMass (fun _ => q) x`. Given the chosen index the coordinates are independent; the
mixture itself need not be a product law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169; §6.2.1, Theorem 6.18 and collision analysis, pp. 179–181. Vadhan
discloses a seed in strong extraction. This experiment instead conceals a planting index and
compares a product reference law with a mixture of product laws. -/
noncomputable def ratio (α : I → ℝ) (f : A → ℝ) (x : I → A) := ∑ i,α i*f (x i)

private theorem factor [DecidableEq I] (q : A → ℝ) (g : I → A → ℝ) :
    (∑ x : I → A, productMass (fun _ : I => q) x*(∏ i,g i (x i))) = ∏ i, ∑ a,q a*g i a := by
  classical
  simp only [productMass,← prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : I ↦ A) (fun i a ↦ q a*g i a)).symm

/-- **Exact chi-square dilution.** Let `q` be real symbol weights with `∑ a, q a = 1`, let
`f` be a real symbol likelihood with `∑ a, q a * f a = 1`, and let `α` be real index weights
with `∑ i, α i = 1`. Then the sum over all tuples `x` of
`productMass (fun _ => q) x * (ratio α f x - 1) ^ 2` equals
`(∑ i, α i ^ 2) * (∑ a, q a * (f a - 1) ^ 2)`. No sign condition is needed. When `q`, `α` and
`f` are nonnegative, the left side is the chi-square divergence of the hidden-index mixture
from the product reference, and the right side is the symbol chi-square divergence times the
sum of squared index weights.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169; §6.2.1, Theorem 6.18 and collision analysis, pp. 179–181. The
book relates quadratic distance to extraction. This exact factorization for a one-coordinate
change with an unobserved index is derived here. -/
theorem dilution [DecidableEq I] (q f : A → ℝ) (α : I → ℝ) (unit : ∑ a, q a = 1)
    (mean : (∑ a, q a * f a) = 1) (index : ∑ i, α i = 1) :
    (∑ x : I → A,productMass (fun _ : I => q) x*(ratio α f x-1)^2) =
      (∑ i,α i^2)*(∑ a,q a*(f a-1)^2) := by
  classical
  let t := fun a ↦ f a-1
  have zero : (∑ a,q a*t a)=0 := by simp only [t,mul_sub,mul_one,sum_sub_distrib,unit,mean,sub_self]
  have cent x : ratio α f x-1=∑ i,α i*t (x i) := by
    simp only [ratio,t,mul_sub,mul_one,sum_sub_distrib,index]
  have cov (i j : I) : (∑ x : I → A,productMass (fun _ : I => q) x*(t (x i)*t (x j))) =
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
      (∑ i, ∑ j,productMass (fun _ : I => q) x*(α i*t (x i)*(α j*t (x j)))) =
        ∑ i, ∑ j,(α i*α j)*(productMass (fun _ : I => q) x*(t (x i)*t (x j))) := by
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
