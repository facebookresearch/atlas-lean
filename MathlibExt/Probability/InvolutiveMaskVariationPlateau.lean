/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Variation plateaus under a hidden involution

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.3, random translations, pp. 57–58; §6.1.1, statistical difference, p. 169. Vadhan translates
sets and compares event masses. The random involution channel and the entire minimizing plateau
are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.InvolutiveMaskVariationPlateau
open Finset

/-- **Variation after mixing a hidden relabeling with the identity.** Write $d$
for the signed difference of the two source laws. With chance $t$ both experiments use
the same involutive label permutation; the choice is not included in the observed label.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.3, random translations, pp. 57–58; §6.1.1, statistical difference, p. 169. Vadhan compares
event masses and studies translations. This two-action hidden mask is defined here. -/
noncomputable def masked {I : Type*} [Fintype I] (f : Equiv.Perm I) (d : I → ℝ) (t : ℝ) :=
  (∑ i,|(1-t)*d i+t*d (f i)|)/2

/-- **The whole minimizing plateau is the intersection of the orbitwise bias intervals.**
On a finite alphabet take an involutive permutation, including possible fixed points.
Uniform mixing minimizes the masked variation. For any candidate mixing probability the
excess is one fourth of the sum of the positive excesses of attenuated orbit differences
over absolute orbit sums, counting each label. Equality therefore requires every orbit's
inequality separately. In particular an exactly cancelling nonconstant pair makes the
half mixture the unique minimizer.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.3, random translations, pp. 57–58; §6.1.1, statistical difference, p. 169. Vadhan gives the
half-norm form of statistical difference. The excess and equality region under a hidden
involution are proved here. -/
theorem plateau {I : Type*} [Fintype I] (f : Equiv.Perm I) (invol : ∀ i, f (f i) = i)
    (d : I → ℝ) (t : ℝ) :
    let a := fun i ↦ |d i+d (f i)|; let b := fun i ↦ |d i-d (f i)|; let z := |1-2*t|
    4*(masked f d t-masked f d (1/2))=(∑ i,max 0 (z*b i-a i)) ∧
      masked f d (1/2) ≤ masked f d t ∧
      (masked f d t=masked f d (1/2) ↔ ∀ i,z*b i ≤ a i) ∧
        ((∃ i,a i=0 ∧ b i≠0) → (masked f d t=masked f d (1/2) ↔ t=1/2)) := by
  classical
  intro a b z
  have scalar (x y : ℝ) : |x|+|y|=max |x+y| |x-y| := by
    simp only [abs_eq_max_neg,max_def]; split_ifs <;> linarith
  have form (s : ℝ) : 4*masked f d s=∑ i,max (a i) (|1-2*s| * b i) := by
    let v := fun i ↦ (1-s)*d i+s*d (f i)
    have eq := Equiv.sum_comp f (fun i ↦ |v i|)
    change 4*((∑ i,|v i|)/2)=_; rw [show 4*((∑ i,|v i|)/2)=(∑ i,|v i|)+(∑ i,|v i|) by ring]
    conv_lhs => rhs; rw [← eq]
    rw [← sum_add_distrib]; apply sum_congr rfl; intro i _
    rw [scalar]; dsimp [v,a,b]; rw [invol]
    have u : (1-s)*d i+s*d (f i)+((1-s)*d (f i)+s*d i)=d i+d (f i) := by ring
    have w : (1-s)*d i+s*d (f i)-((1-s)*d (f i)+s*d i)=(1-2*s)*(d i-d (f i)) := by ring
    rw [u,w,abs_mul]
  have baseline : 4*masked f d (1/2)=∑ i,a i := by
    rw [form]; norm_num [a]
  have gap : 4*(masked f d t-masked f d (1/2))=∑ i,max 0 (z*b i-a i) := by
    rw [mul_sub,form,baseline,← sum_sub_distrib]; apply sum_congr rfl; intro i _
    change max (a i) (z*b i)-a i=_; simp only [max_def]; split_ifs <;> linarith
  have nn i : 0 ≤ max 0 (z*b i-a i) := le_max_left ..
  have non : 0 ≤ ∑ i,max 0 (z*b i-a i) := sum_nonneg fun i _ ↦ nn i
  have min : masked f d (1/2) ≤ masked f d t := by linarith only [gap,non]
  have iff' : masked f d t=masked f d (1/2) ↔ ∀ i,z*b i ≤ a i := by
    constructor
    · intro eq; rw [eq,sub_self,mul_zero] at gap
      have h := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ nn i)).mp gap.symm
      intro i; have u := le_max_right 0 (z*b i-a i); rw [h i (mem_univ i)] at u; linarith
    · intro bd; have zeros i : max 0 (z*b i-a i)=0 := max_eq_left (sub_nonpos.mpr (bd i))
      simp_rw [zeros,sum_const_zero] at gap; linarith
  refine ⟨gap,min,iff',?_⟩; rintro ⟨i,ai,bi⟩; constructor
  · intro same; have le := iff'.mp same i; rw [ai] at le
    have p : 0 < b i := lt_of_le_of_ne (abs_nonneg _) (Ne.symm bi)
    have zero : z=0 := le_antisymm (by by_contra! h; exact (mul_pos h p).not_ge le) (abs_nonneg _)
    have u := abs_eq_zero.mp zero; linarith
  · rintro rfl; rfl

end MathlibExt.Probability.InvolutiveMaskVariationPlateau
