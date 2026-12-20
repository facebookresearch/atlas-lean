/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import MathlibExt.LinearAlgebra.Matrix.Compound
import Mathlib.Tactic.Linarith

/-!
# The determinantal Hlawka inequality

Stack Gram factors for three positive semidefinite matrices. For each sum of the matrices,
zero out the omitted blocks of rows, leaving the same row labels for all seven determinants.
Cauchy–Binet then expands each determinant in the same nonnegative squared minors. A minor
survives precisely when it avoids every omitted block, so its coefficients can be compared
before summing.
-/

@[expose] public section

open Finset Set.powersetCard
open scoped ComplexOrder MatrixOrder

namespace Matrix
namespace DeterminantalHlawka

variable {n : ℕ}

private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev Rect (n : ℕ) := Matrix (Fin (3 * n)) (Fin n) ℂ
private abbrev Rows (n : ℕ) := Set.powersetCard (Fin (3 * n)) n

private def stack (X : Fin 3 → M n) (omitBlocks : Finset (Fin 3)) : Rect n := of fun r j ↦
  if r.divNat ∈ omitBlocks then 0 else X r.divNat r.modNat j

private def gramSum (X : Fin 3 → M n) (omitBlocks : Finset (Fin 3)) :=
  ∑ g : Fin 3, if g ∈ omitBlocks then 0 else (X g)ᴴ * X g

private lemma stack_gram (X : Fin 3 → M n) (L : Finset (Fin 3)) :
    (stack X L)ᴴ * stack X L = gramSum X L := by
  ext i j
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [gramSum, Matrix.sum_apply]
  apply sum_congr rfl
  intro g _
  have he (a : Fin n) : finProdFinEquiv.symm (finProdFinEquiv (g, a)) = (g, a) :=
    finProdFinEquiv.symm_apply_apply _
  have hd (a : Fin n) : (finProdFinEquiv (g, a)).divNat = g := congrArg Prod.fst (he a)
  have hm (a : Fin n) : (finProdFinEquiv (g, a)).modNat = a := congrArg Prod.snd (he a)
  by_cases h : g ∈ L <;> simp [stack, hd, hm, h, conjTranspose_apply, Matrix.mul_apply]

private abbrev pick (s : Rows n) := ofFinEmbEquiv.symm s
private abbrev avoids (s : Rows n) (g : Fin 3) := ∀ i, (pick s i).divNat ≠ g
private noncomputable def mass (X : Fin 3 → M n) (s : Rows n) :=
  Complex.normSq (((stack X ∅).submatrix (pick s) id).det)

private lemma contribution (X : Fin 3 → M n) (L : Finset (Fin 3)) (s : Rows n) :
    Complex.normSq (((stack X L).submatrix (pick s) id).det) =
      if ∀ g ∈ L, avoids s g then mass X s else 0 := by
  classical
  split_ifs with h
  · unfold mass
    congr 2; apply Matrix.ext; intro i j
    have hn : (pick s i).divNat ∉ L := fun hm ↦ h _ hm i rfl
    simp [stack, submatrix_apply, hn]
  · push Not at h
    obtain ⟨g, hg, hi⟩ := h
    simp only [avoids, not_forall, not_not] at hi
    obtain ⟨i, hi⟩ := hi
    rw [det_eq_zero_of_row_eq_zero i (by intro j; simp [stack, submatrix_apply, hi, hg])]
    simp

private lemma expand (X : Fin 3 → M n) (L : Finset (Fin 3)) :
    (gramSum X L).det.re = ∑ s : Rows n, if ∀ g ∈ L, avoids s g then mass X s else 0 := by
  classical
  rw [← stack_gram, det_mul_eq_sum_minors, Complex.re_sum]
  apply sum_congr rfl
  intro s _
  let B := (stack X L).submatrix (pick s) id
  change (Bᴴ.det * B.det).re = _
  rw [det_conjTranspose, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  exact contribution X L s

private lemma combine (X : Fin 3 → M n) :
    (gramSum X {2}).det.re + (gramSum X {1}).det.re + (gramSum X {0}).det.re ≤
      (gramSum X ∅).det.re + (gramSum X {1, 2}).det.re + (gramSum X {0, 2}).det.re +
        (gramSum X {0, 1}).det.re := by
  classical
  simp only [expand, ← sum_add_distrib]
  apply sum_le_sum
  intro s _
  -- The propositions record which blocks the selected rows avoid. The three pair sums omit
  -- one block each, while a single summand omits two blocks.
  have count (a b c : Prop) [Decidable a] [Decidable b] [Decidable c] (m : ℝ) (hm : 0 ≤ m) :
      (if c then m else 0) + (if b then m else 0) + (if a then m else 0) ≤
        m + (if b ∧ c then m else 0) + (if a ∧ c then m else 0) + (if a ∧ b then m else 0) := by
    by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp [ha, hb, hc] <;> linarith
  simpa using count (avoids s 0) (avoids s 1) (avoids s 2) (mass X s) (Complex.normSq_nonneg _)

end DeterminantalHlawka

open DeterminantalHlawka in
/-- **Hlawka's inequality for determinants of positive semidefinite matrices.**
For complex Hermitian positive semidefinite $A,B,C$ of the same size,
$\operatorname{Re}\det(A+B)+\operatorname{Re}\det(A+C)+\operatorname{Re}\det(B+C)
\le\operatorname{Re}\det(A+B+C)+\operatorname{Re}\det A+\operatorname{Re}\det B
+\operatorname{Re}\det C$. No invertibility or commutativity of the summands is assumed.

Source: M. Lin, *A determinantal inequality for positive definite matrices*, Electron. J.
Linear Algebra 27 (2014), 821–826, Theorem 1.1, states this inequality, rearranged, for positive
semidefinite matrices. See also W. Berndt and S. Sra, *Hlawka–Popoviciu inequalities on positive
definite tensors*, Linear Algebra and its Applications 486 (2015), 317–327
(https://doi.org/10.1016/j.laa.2015.08.028), read in arXiv:1411.0065v2, Corollary 2.3, (2.5),
p. 3 (https://arxiv.org/pdf/1411.0065v2#page=3), for positive definite matrices: the determinant
is the sign-character case of their immanant inequality, and their Remark 2.5 points to Lin's
result. -/
theorem PosSemidef.det_hlawka {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    (A + B).det.re + (A + C).det.re + (B + C).det.re ≤
      (A + B + C).det.re + A.det.re + B.det.re + C.det.re := by
  let X : Fin 3 → M n := ![CFC.sqrt A, CFC.sqrt B, CFC.sqrt C]
  have gram (T : M n) (hT : T.PosSemidef) : (CFC.sqrt T)ᴴ * CFC.sqrt T = T := by
    rw [(nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg T)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self T hT.nonneg]
  simpa [X, gramSum, Fin.sum_univ_three, gram A hA, gram B hB, gram C hC, add_assoc] using combine X

end Matrix
