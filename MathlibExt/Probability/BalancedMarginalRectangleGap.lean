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
# Rectangle advantage with matched marginals

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1.1, Definition 7.1, p. 214; §8.2.1, combinatorial rectangles, p. 292; §6.1.1, Definition 6.2,
p. 169. Vadhan defines restricted-test indistinguishability and describes combinatorial
rectangles. This two-row matched-marginal extremum is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.BalancedMarginalRectangleGap
open Finset
variable {Y : Type*} [Fintype Y]

/-- **Signed acceptance gap of a bit-by-label rectangle.** Restrict the first
coordinate to the given bit set and the second to the given label set. The signed
entries are the first joint law minus the second.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1.1, Definition 7.1, p. 214; §8.2.1, combinatorial rectangles, p. 292; §6.1.1, Definition 6.2,
p. 169. Vadhan describes combinatorial rectangles and defines distinguishing advantage. This
score uses two possible row labels. -/
noncomputable def gap (d : Bool → Y → ℝ) (R : Finset Bool) (S : Finset Y) := ∑ b ∈ R,∑ y ∈ S,d b y

/-- **Matched marginals halve the best rectangle advantage on a bit-by-label table.** Let the
differences of two bit-by-label tables sum to zero in each row and each column. The largest absolute
rectangle gap is exactly half the unrestricted total variation. It is attained by one row and that
row's positive columns. For the false row, attaining the positive signed optimum is equivalent to
including every strictly positive entry and no strictly negative entry. Zeros are free. When all
discrepancies vanish every rectangle is optimal.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.1.1, Definition 7.1, p. 214; §8.2.1, combinatorial rectangles, p. 292; §6.1.1, Definition 6.2,
p. 169. Vadhan defines the advantage of a restricted distinguisher and describes rectangle
events. This exact extremum and equality criterion are proved here. -/
theorem optimum (d : Bool → Y → ℝ) (row : ∀ b, (∑ y, d b y) = 0)
    (col : ∀ y, d false y + d true y = 0) :
    let pos := univ.filter (fun y ↦ 0<d false y); let M := ∑ y ∈ pos,d false y
    let tv := (∑ b,∑ y,|d b y|)/2
    (∀ R S,|gap d R S| ≤ M) ∧ gap d {false} pos=M ∧ M=tv/2 ∧
      ∀ S : Finset Y,gap d {false} S=M ↔
        (∀ y,0<d false y → y ∈ S) ∧ (∀ y,d false y<0 → y ∉ S) := by
  classical
  intro pos M tv
  have opp y : d true y= -d false y := by linarith [col y]
  let f := d false
  have loss (S : Finset Y) : M-(∑ y ∈ S,f y)=∑ y,
      ((if 0<f y ∧ y ∉ S then f y else 0)+(if f y<0 ∧ y ∈ S then -f y else 0)) := by
    dsimp only [M,pos]; rw [sum_filter]
    have whole : (∑ y ∈ S,f y)=∑ y,if y ∈ S then f y else 0 := by rw [← sum_filter]; simp
    rw [whole,← sum_sub_distrib]; apply sum_congr rfl; intro y _; dsimp [f]; split_ifs <;> grind
  have non (S : Finset Y) y : 0 ≤ (if 0<f y ∧ y ∉ S then f y else 0)+
      (if f y<0 ∧ y ∈ S then -f y else 0) := by split_ifs <;> linarith
  have ub (S : Finset Y) : (∑ y ∈ S,f y) ≤ M := by
    have h := loss S; linarith [sum_nonneg (s := univ) (fun y _ ↦ non S y)]
  have lb S : -M ≤ ∑ y ∈ S,f y := by
    have z := sum_add_sum_compl S f; rw [show (∑ y,f y)=0 from row false] at z; linarith [ub Sᶜ]
  have mag S : |∑ y ∈ S,f y| ≤ M := abs_le.mpr ⟨lb S,ub S⟩
  refine ⟨?_,by simp [gap,M],?_,?_⟩
  · intro R S; dsimp [gap]; rw [show R=univ.filter (· ∈ R) by ext; simp,sum_filter,Fintype.sum_bool]
    by_cases b : true ∈ R <;> by_cases c : false ∈ R <;>
      simp only [b,c,ite_true,ite_false,opp,sum_neg_distrib,neg_add_cancel,
        add_zero,zero_add,abs_neg,abs_zero] <;>
      first | exact mag S | exact (abs_nonneg _).trans (mag S)
  · have ident y : |f y|=2*(if 0<f y then f y else 0)-f y := by
      by_cases h : 0<f y
      · rw [ite_eq_left h,abs_of_pos h]; ring
      · rw [ite_eq_right h,abs_of_nonpos (le_of_not_gt h)]; ring
    dsimp only [tv]; rw [Fintype.sum_bool]; simp_rw [opp,abs_neg]
    change M=((∑ y,|f y|)+∑ y,|f y|)/2/2
    have plus : (∑ y,if 0<f y then f y else 0)=M := by dsimp [M,pos,f]; rw [sum_filter]
    simp_rw [ident,sum_sub_distrib,← mul_sum,plus,show (∑ y,f y)=0 from row false]; ring
  · intro S; simp only [gap,sum_singleton]; have h := loss S
    constructor
    · intro eq; change (∑ y ∈ S,f y)=M at eq; rw [eq,sub_self] at h
      have each y := (sum_eq_zero_iff_of_nonneg (fun y _ ↦ non S y)).mp h.symm y (mem_univ _)
      constructor <;> intro y hy <;> by_contra no <;> specialize each y <;>
        dsimp [f] at each <;> split_ifs at each <;> grind
    · rintro ⟨plus,minus⟩; have z y : (if 0<f y ∧ y ∉ S then f y else 0)+
          (if f y<0 ∧ y ∈ S then -f y else 0)=0 := by
        dsimp [f]; split_ifs <;> grind
      simp_rw [z,sum_const_zero] at h; linarith

end MathlibExt.Probability.BalancedMarginalRectangleGap
