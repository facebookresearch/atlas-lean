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
# Delete-one effects on a self-normalized mean

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite oracle averages, p. 24. Vadhan studies averages of finite oracle scores. The
weighted delete-one identity and its ordering consequences are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.DeleteOneRatioMonotonicity
open Finset
variable {I : Type*} [DecidableEq I]

/-- **Pooled mean on a sampled batch.** Divide the total weighted score in the
batch by its total weight. The results below use only nonempty batches of positive weight.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite oracle averages, p. 24. Vadhan samples a finite oracle to estimate its average.
Here observations have unequal positive weights. -/
noncomputable def pooled (w x : I → ℝ) (S : Finset I) := (∑ i ∈ S,w i*x i)/(∑ i ∈ S,w i)

/-- **Difference from the average deleted ratio.** Take a batch of at least two
positive-weight observations and average the pooled means from dropping each observation
once. The full mean minus this average, scaled by twice the total weight times the batch
size, is the sum over ordered pairs of their weight product, score difference and
difference in reciprocal remaining weights. If scores are nondecreasing with weights,
the full mean is at least the average deleted mean. Equality then holds exactly when
all pairs of unequal weights have equal scores, even if many weights are tied.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite oracle averages, p. 24. Vadhan uses finite sample means. The deletion identity and
sign certificate for self-normalized weighted scores are proved here. -/
theorem compare (w x : I → ℝ) (S : Finset I) (size : 2 ≤ S.card) (pos : ∀ i ∈ S, 0 < w i) :
    let W := ∑ i ∈ S,w i; let m := pooled w x S; let d := fun i ↦ pooled w x (S.erase i)
    let u := fun i ↦ (W-w i)⁻¹; let term := fun i j ↦ w i*w j*(x i-x j)*(u i-u j)
    2*W*((S.card:ℝ)*m-∑ i ∈ S,d i)=∑ i ∈ S,∑ j ∈ S,term i j ∧
      ((∀ i ∈ S,∀ j ∈ S,w i<w j → x i≤x j) →
        (∑ i ∈ S,d i)≤S.card*m ∧ ((∑ i ∈ S,d i)=S.card*m ↔
          ∀ i ∈ S,∀ j ∈ S,w i≠w j → x i=x j)) := by
  intro W m d u term
  have non : S.Nonempty := card_pos.mp (by omega)
  have wp : 0<W := sum_pos pos non
  have total : m*W=∑ i ∈ S,w i*x i := by
    change ((∑ i ∈ S,w i*x i)/W)*W=_; exact div_mul_cancel₀ _ wp.ne'
  have rest i (hi : i ∈ S) : 0<W-w i := by
    have h := sum_erase_add S w hi
    have n : (S.erase i).Nonempty := card_pos.mp (by rw [card_erase_of_mem hi]; omega)
    have a := sum_pos (fun j hj ↦ pos j (mem_of_mem_erase hj)) n; dsimp [W]; linarith
  have del i (hi : i ∈ S) : m-d i=u i*w i*(x i-m) := by
    have a := sum_erase_add S (fun j ↦ w j*x j) hi; have b := sum_erase_add S w hi
    have ea : (∑ j ∈ S.erase i,w j*x j)=m*W-w i*x i := by linarith
    have eb : (∑ j ∈ S.erase i,w j)=W-w i := by dsimp [W]; linarith
    dsimp only [d,pooled,u]; rw [ea,eb]; field_simp [(rest i hi).ne']; ring
  let v := fun i j ↦ w i*w j*(x i-x j)*u i
  have row i : (∑ j ∈ S,v i j)=W*(u i*w i*(x i-m)) := by
    have cell j : v i j=(u i*w i*x i)*w j-(u i*w i)*(w j*x j) := by dsimp [v]; ring
    simp_rw [cell,sum_sub_distrib,← mul_sum]; rw [← total]; change _*W-_= _; ring
  have id : 2*W*(S.card*m-∑ i ∈ S,d i)=∑ i ∈ S,∑ j ∈ S,term i j := by
    have sym i j : term i j=v i j+v j i := by dsimp [term,v]; ring
    have srow : (∑ i ∈ S,∑ j ∈ S,v i j)=W*(S.card*m-∑ i ∈ S,d i) := by
      rw [sum_congr rfl (fun i hi ↦ (row i).trans (congrArg (W*·) (del i hi).symm))]
      rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul]
    simp_rw [sym,sum_add_distrib]; rw [sum_comm (f := fun i j ↦ v j i),srow]; ring
  refine ⟨id,?_⟩; intro mono
  have grow i j (hi : i ∈ S) (hj : j ∈ S) (lt : w i<w j) : u i<u j := by
    exact (inv_lt_inv₀ (rest i hi) (rest j hj)).mpr (by linarith)
  have ge i j (hi : i ∈ S) (hj : j ∈ S) : 0≤term i j := by
    dsimp only [term]; rcases lt_trichotomy (w i) (w j) with h|h|h
    · exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (mul_pos (pos _ hi) (pos _ hj)).le
          (sub_nonpos.mpr (mono _ hi _ hj h)))
        (sub_nonpos.mpr (grow _ _ hi hj h).le)
    · simp [u,h]
    · positivity [sub_nonneg.mpr (mono _ hj _ hi h),sub_nonneg.mpr (grow _ _ hj hi h).le,
        pos _ hi,pos _ hj]
  have z := sum_nonneg (s := S) (fun i hi ↦ sum_nonneg (s := S) (fun j hj ↦ ge i j hi hj))
  refine ⟨by nlinarith,⟨?_,?_⟩⟩
  · intro equal i hi j hj ne; have zero : (∑ i ∈ S,∑ j ∈ S,term i j)=0 := by rw [← id,equal]; ring
    have one := (sum_eq_zero_iff_of_nonneg
      (fun i hi ↦ sum_nonneg (fun j hj ↦ ge i j hi hj))).mp zero i hi
    have it := (sum_eq_zero_iff_of_nonneg (fun j hj ↦ ge i j hi hj)).mp one j hj
    have dif : u i≠u j := by
      rcases lt_or_gt_of_ne ne with h|h; exacts [(grow _ _ hi hj h).ne,(grow _ _ hj hi h).ne.symm]
    dsimp only [term] at it; rcases mul_eq_zero.mp it with h|h
    · exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_pos (pos _ hi) (pos _ hj)).ne')
    · exact False.elim (dif (sub_eq_zero.mp h))
  · intro flat; have cell i (hi : i ∈ S) j (hj : j ∈ S) : term i j=0 := by
      by_cases eq : w i=w j; · simp [term,u,eq]
      simp [term,flat i hi j hj eq]
    rw [sum_congr rfl (fun i hi ↦ sum_eq_zero (fun j hj ↦ cell i hi j hj)),sum_const_zero] at id
    nlinarith

end MathlibExt.Probability.DeleteOneRatioMonotonicity
