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
# Stationarity after a survival transform

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and row evolution, pp. 35–36; §4.2, staying in a vertex set, pp. 93–94.
Vadhan analyzes paths staying inside a set. The homogeneous eigenfunction transform and
stationary-law correspondence here are local, not an assertion of convergence to
quasi-stationarity.
-/

@[expose] public section
namespace MathlibExt.Probability.SurvivalEigenlawTransform
open Finset
variable {I : Type*} [Fintype I]

/-- **Mass still present.** Start with the supplied row masses, then apply the same finite
real kernel once per time step. Nonnegative rows of mass at most one model killing by the
missing row mass. The iteration records only mass that has not been killed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and row evolution, pp. 35–36; §4.2, staying in a vertex set, pp. 93–94.
Vadhan tracks walks remaining in a set of vertices. This notation permits any finite
substochastic matrix. -/
noncomputable def live (P : I → I → ℝ) (a : I → ℝ) : ℕ → I → ℝ
  | 0 => a
  | n+1 => fun j ↦ ∑ i,live P a n i*P i j

/-- **Survival transform.** For a real kernel `P`, a real function `h` and a real `r`, the
entry from `i` to `j` is `P i j * h j / (r * h i)`. The definition is unrestricted: by Lean's
division convention the entry is zero when `r * h i = 0`. When `P` has nonnegative entries,
`h` is strictly positive, `r` is positive and `P h = r h`, every transformed row is a
probability law (`law`).

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and row evolution, pp. 35–36; §4.2, staying in a vertex set, pp. 93–94.
The book restricts a walk to a vertex set. This time-homogeneous change of kernel is derived
using a right eigenfunction. -/
noncomputable def tilt (P : I → I → ℝ) (h : I → ℝ) (r : ℝ) (i j : I) := P i j*h j/(r*h i)

/-- **Geometric surviving mass and an invariant transformed law.** Let `P` be a real kernel
on a finite type with nonnegative entries, `h` a strictly positive function and `r` a
positive real with `P h = r h`. Then the transformed kernel `tilt P h r` has nonnegative
entries and every row sums to one. For any real row `a`, including zero, the row with
entries `a i * h i` is stationary for the transform iff `a P = r a`. If moreover `a P = r a`
and the entries of `a` sum to one, then for every `n` the total of `live P a n` is `r ^ n`
and each entry of `live P a n` divided by `r ^ n` equals the corresponding entry of `a`.
Survival probabilities additionally require nonnegative initial mass and substochastic
original rows; the identities themselves are algebraic.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and row evolution, pp. 35–36; §4.2, staying in a vertex set, pp. 93–94.
Vadhan gives a bound for avoiding the complement of a vertex set. This exact eigenlaw statement
does not assert existence or attraction of a quasi-stationary law. -/
theorem law (P : I → I → ℝ) (nn : ∀ i j, 0 ≤ P i j) (h : I → ℝ) (hp : ∀ i, 0 < h i)
    (r : ℝ) (rp : 0 < r) (right : ∀ i, (∑ j, P i j * h j) = r * h i) (a : I → ℝ) :
    ((∀ i j, 0 ≤ tilt P h r i j) ∧ ∀ i, ∑ j,tilt P h r i j=1) ∧
      ((∀ j, (∑ i,a i*h i*tilt P h r i j)=a j*h j) ↔ ∀ j, (∑ i,a i*P i j)=r*a j) ∧
      ((∀ j, (∑ i,a i*P i j)=r*a j) → (∑ i,a i)=1 → ∀ n,
        (∑ i,live P a n i)=r^n ∧ ∀ i,live P a n i/r^n=a i) := by
  have row i : (∑ j,tilt P h r i j)=1 := by
    unfold tilt; rw [← sum_div,right,div_self (mul_ne_zero rp.ne' (hp i).ne')]
  have eq j : (∑ i,a i*h i*tilt P h r i j) = (∑ i,a i*P i j)*(h j/r) := by
    rw [sum_mul]; apply sum_congr rfl; intro i _; unfold tilt; field_simp [(hp i).ne']
  refine ⟨⟨fun i j ↦ div_nonneg (mul_nonneg (nn i j) (hp j).le) (mul_pos rp (hp i)).le,row⟩,?_,?_⟩
  · constructor <;> intro stat j <;> have z := stat j
    · rw [eq] at z; field_simp [rp.ne'] at z; exact (mul_right_cancel₀ (hp j).ne') (by linarith)
    · rw [eq,z]; field_simp
  · intro left unit n
    have profile (m : ℕ) (i : I) : live P a m i=r^m*a i := by
      induction m generalizing i with
      | zero => simp [live]
      | succ m ih => simp only [live,ih,mul_assoc,← mul_sum,left,pow_succ]
    constructor
    · simp_rw [profile,← mul_sum,unit,mul_one]
    · intro i; rw [profile]; field_simp

end MathlibExt.Probability.SurvivalEigenlawTransform
