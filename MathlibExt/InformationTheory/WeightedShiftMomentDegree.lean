/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic

/-!
# Moment cancellation in shifted evaluation sums

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14 and Proposition 5.15, pp. 139–140. Vadhan encodes messages by polynomial
evaluations. The weighted translated readout and its exact degree and kernel are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.WeightedShiftMomentDegree
open Finset Polynomial
variable {F I : Type*} [Field F] [CharZero F] [Fintype I]

/-- **Weighted readout on translated field sites.** The output polynomial at $x$ is
the linear combination of message evaluations at $x+t_i$. Shifts need not be distinct
and the weights need not sum to one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14 and Proposition 5.15, pp. 139–140. Vadhan evaluates a message polynomial
at field sites. This linear combination of translated evaluations is defined here. -/
noncomputable def stencil (w t : I → F) (p : F[X]) := ∑ i,C (w i)*p.comp (X+C (t i))

/-- **The first surviving shift moment fixes the degree loss and the top coefficient.**
Work over a field of characteristic zero with finitely many weighted shifts. Suppose
all moments below order $r$ vanish and the moment at $r$ is nonzero. Every nonzero
polynomial of smaller degree is annihilated. For degree $n$ at least $r$, the result has
degree $n-r$ and its leading coefficient is the input leading coefficient times the
binomial coefficient at $n-r$ and the surviving moment. Thus no additional cancellation
at higher input degrees is possible.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14 and Proposition 5.15, pp. 139–140. Vadhan relates evaluation codes to
polynomial degree. The moment criterion for a translated measurement stencil is proved here. -/
theorem degreeLoss (w t : I → F) (r : ℕ) (p : F[X]) (nz : p ≠ 0) :
    let M := fun k : ℕ ↦ ∑ i,w i*(t i)^k
    (∀ k < r,M k=0) → M r≠0 → let n := p.natDegree; let q := stencil w t p
      (q=0 ↔ n<r) ∧ (r ≤ n → q.natDegree=n-r ∧
        q.leadingCoeff=p.leadingCoeff*(n.choose (n-r):F)*M r) := by
  intro M vanish top n q
  have translated i j : (p.comp (X+C (t i))).coeff j=
      ∑ l ∈ range (n+1),p.coeff l*((t i)^(l-j)*(l.choose j:F)) := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    simp only [Polynomial.sum_comp,mul_comp,C_comp,pow_comp,X_comp,finsetSum_coeff,coeff_C_mul,
      coeff_X_add_C_pow]
    rfl
  have coeff j : q.coeff j=∑ l ∈ range (n+1),p.coeff l*(l.choose j:F)*M (l-j) := by
    dsimp only [q,stencil]; rw [finsetSum_coeff]; simp only [coeff_C_mul,translated,mul_sum]
    rw [sum_comm]; apply sum_congr rfl; intro l _; dsimp only [M]; rw [mul_sum]
    apply sum_congr rfl; intro i _; ring
  have noTerm l j (small : l<j+r) : p.coeff l*(l.choose j:F)*M (l-j)=0 := by
    by_cases h : l<j
    · simp [Nat.choose_eq_zero_of_lt h]
    · rw [vanish _ (by omega),mul_zero]
  have above j (h : n<j+r) : q.coeff j=0 := by
    rw [coeff]; apply sum_eq_zero; intro l hl; have := mem_range.mp hl; exact noTerm _ _ (by omega)
  by_cases h : n<r
  · have zero : q=0 := by ext i; simpa using above i (by omega)
    exact ⟨iff_of_true zero h,
      fun le ↦ (h.not_ge le).elim⟩
  · have le : r ≤ n := by omega
    have c : q.coeff (n-r)=p.leadingCoeff*(n.choose (n-r):F)*M r := by
      rw [coeff,sum_eq_single_of_mem n (mem_range.mpr (by omega))]
      · rw [show n-(n-r)=r by omega]; rfl
      · intro l ml ne; have := mem_range.mp ml; exact noTerm _ _ (by omega)
    have cn : q.coeff (n-r)≠0 := by
      rw [c]; apply mul_ne_zero _ top; apply mul_ne_zero (leadingCoeff_ne_zero.mpr nz)
      exact_mod_cast (Nat.choose_pos (Nat.sub_le n r)).ne'
    have deg := natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr
      (fun j hj ↦ above j (by omega))) cn
    exact ⟨iff_of_false (by intro z; simp [z] at cn) h,
      fun _ ↦ ⟨deg,by rw [← coeff_natDegree,deg,c]⟩⟩

end MathlibExt.InformationTheory.WeightedShiftMomentDegree
