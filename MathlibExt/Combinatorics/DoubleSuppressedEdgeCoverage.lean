/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Coverage losses when two sites are suppressed

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, bipartite neighborhood size, pp. 81–82; §2.3.1, independent trials, pp. 24–25. Vadhan
measures distinct bipartite neighbors. The independent-activation model with two parents per
object and its inverse are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.DoubleSuppressedEdgeCoverage
open Finset Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Expected covered weight of objects with one parent in each bank.**
Each cell contains the weight of objects having the indicated two parents. Independent
activation of either named parent covers its objects; an inactive parent has rate zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, bipartite neighborhood size, pp. 81–82; §2.3.1, independent trials, pp. 24–25. Vadhan
defines neighborhoods of selected sites. The weighted two-bank independent coverage statistic is
defined here. -/
def coverage (W : Matrix I I ℝ) (p q : I → ℝ) :=
  ∑ i,∑ j,W i j*(p i+q j-p i*q j)

/-- **Double suppression exposes the weighted activity matrix and its two odds equations.**
For two finite indexed banks with positive activation rates, suppress any one parent or
one parent from each bank. Pair losses in excess of the two individual losses recover
weights times both activation rates. The singles give this observed matrix times the
opposite bank's failure odds, and the transposed system for the other bank. Consequently
an invertible observed matrix identifies both activity vectors and all original weights.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, bipartite neighborhood size, pp. 81–82; §2.3.1, independent trials, pp. 24–25. Vadhan
counts distinct neighbors. The suppression differences and inverse for two-parent coverage are
proved here. -/
theorem recover (W : Matrix I I ℝ) (p q : I → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    let off := fun (f : I → ℝ) i j ↦ if j=i then 0 else f j
    let L := fun i ↦ coverage W p q-coverage W (off p i) q
    let R := fun j ↦ coverage W p q-coverage W p (off q j)
    let M : Matrix I I ℝ := fun i j ↦ coverage W p q-coverage W (off p i) (off q j)-L i-R j
    let odds := fun (f : I → ℝ) i ↦ 1/f i-1
    (∀ i j,M i j=W i j*p i*q j) ∧ M *ᵥ odds q=L ∧ M.transpose *ᵥ odds p=R ∧
      (∀ u v : I → ℝ,(M *ᵥ u=L ∧ M.transpose *ᵥ v=R) ↔
        M *ᵥ (u-odds q)=0 ∧ M.transpose *ᵥ (v-odds p)=0) ∧
      ∀ _ : Invertible M,
        (∀ i,p i=(1+(M⁻¹.transpose *ᵥ R) i)⁻¹ ∧ q i=(1+(M⁻¹ *ᵥ L) i)⁻¹) ∧
          ∀ i j,W i j=M i j*((1+(M⁻¹.transpose *ᵥ R) i)*(1+(M⁻¹ *ᵥ L) j)) := by
  classical
  intro off L R M odds
  have left (f g : I → ℝ) i : coverage W f g-coverage W (off f i) g=∑ j,W i j*f i*(1-g j) := by
    dsimp only [coverage]; rw [← sum_sub_distrib]
    rw [sum_eq_single i (fun t _ ne ↦ by simp [off,ne]) (by simp)]
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro j _; simp [off]; ring
  have right (f g : I → ℝ) j : coverage W f g-coverage W f (off g j)=∑ i,W i j*g j*(1-f i) := by
    dsimp only [coverage]; rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _
    rw [← sum_sub_distrib,sum_eq_single j (fun t _ ne ↦ by simp [off,ne]) (by simp)]
    simp [off]; ring
  have cell i j : M i j=W i j*p i*q j := by
    change _-_-L i-R j=_; dsimp only [L,R]; rw [show coverage W p q-coverage W (off p i) (off q j)-
      (coverage W p q-coverage W (off p i) q)-(coverage W p q-coverage W p (off q j))=
      (coverage W p (off q j)-coverage W (off p i) (off q j))-
      (coverage W p q-coverage W (off p i) q) by ring]
    rw [left,left,← sum_sub_distrib,sum_eq_single j (fun t _ ne ↦ by simp [off,ne]) (by simp)]
    simp [off]; ring
  have a : M *ᵥ odds q=L := by
    funext i; rw [show L i=_ from left p q i]; dsimp only [mulVec,dotProduct,odds]
    apply sum_congr rfl; intro j _; rw [cell]; field_simp [(hq j).ne']
  have b : M.transpose *ᵥ odds p=R := by
    funext j; rw [show R j=_ from right p q j]; dsimp only [mulVec,dotProduct,odds,transpose_apply]
    apply sum_congr rfl; intro i _; rw [cell]; field_simp [(hp i).ne']
  refine ⟨cell,a,b,?_,?_⟩
  · intro u v; rw [mulVec_sub,mulVec_sub,a,b,sub_eq_zero,sub_eq_zero]
  · intro inst; have eq := congrArg (fun v ↦ M⁻¹ *ᵥ v) a
    have eq' := congrArg (fun v ↦ M⁻¹.transpose *ᵥ v) b
    rw [mulVec_mulVec,nonsing_inv_mul _ (isUnit_det_of_invertible M),one_mulVec] at eq
    rw [mulVec_mulVec,← transpose_mul,mul_nonsing_inv _ (isUnit_det_of_invertible M),
      transpose_one,one_mulVec] at eq'
    rw [← eq,← eq']; dsimp only [odds]; constructor
    · intro i; constructor <;> field_simp [(hp i).ne',(hq i).ne'] <;> ring
    · intro i j; rw [cell]; field_simp [(hp i).ne',(hq j).ne']; ring

end MathlibExt.Combinatorics.DoubleSuppressedEdgeCoverage
