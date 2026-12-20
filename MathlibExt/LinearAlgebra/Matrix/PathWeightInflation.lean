/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Sign
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.Star.Real
import MathlibExt.LinearAlgebra.Matrix.FischerDeterminant
import Mathlib.Tactic.FieldSimp

/-!
# Covariance path weights under conditioning

A complementary-minor identity relates the weight of a path in the full precision matrix to
its weight in a principal block. Fischer's inequality shows that their ratio, when the weights
are nonzero, is at least one. The multiplicative identity itself also covers zero weights.
-/

open Matrix SimpleGraph Finset

namespace PathInflation

private abbrev R {V : Type*} (M : Matrix V V ℝ) (T : Finset V) : Matrix T T ℝ :=
  M.submatrix Subtype.val Subtype.val

private noncomputable abbrev minor {V : Type*} [DecidableEq V] (M : Matrix V V ℝ)
    (T : Finset V) : ℝ :=
  (R M T).det

/- A principal minor of the inverse is the complementary principal minor divided by the
full determinant (Jacobi's identity). -/
private theorem minor_inv {V : Type*} [Fintype V] [DecidableEq V] (K : Matrix V V ℝ)
    (hK : K.PosDef) (S : Finset V) : minor K⁻¹ S = minor K Sᶜ / K.det := by
  let rows (M : Matrix V V ℝ) (T : Finset V) :=
    Matrix.of (T.piecewise M.row (1 : Matrix V V ℝ).row)
  have det_rows (M : Matrix V V ℝ) (T : Finset V) : (rows M T).det = minor M T :=
    Matrix.det_piecewise_one_eq_submatrix_det M T
  have hu : IsUnit K.det := K.isUnit_iff_isUnit_det.mp hK.isUnit
  have hmul : rows K⁻¹ S * K = rows K Sᶜ := by
    ext i j
    by_cases hi : i ∈ S
    · simpa [rows, Matrix.mul_apply, hi] using
        congrArg (fun M : Matrix V V ℝ ↦ M i j) (K.nonsing_inv_mul hu)
    · simpa [rows, Matrix.mul_apply, hi] using
        congrArg (fun M : Matrix V V ℝ ↦ M i j) (one_mul K)
  apply (eq_div_iff hu.ne_zero).2
  simpa only [Matrix.det_mul, det_rows] using congrArg Matrix.det hmul

private theorem disjoint_block_data {V : Type*} [DecidableEq V] (M : Matrix V V ℝ)
    (hM : M.PosSemidef) (P B : Finset V) (hPB : Disjoint P B) :
    let C : Matrix P B ℝ := M.submatrix Subtype.val Subtype.val
    let K := Matrix.fromBlocks (R M P) C Cᴴ (R M B)
    K.PosSemidef ∧ K.det = minor M (P ∪ B) := by
  let e := Equiv.Finset.union P B hPB
  let C : Matrix P B ℝ := M.submatrix Subtype.val Subtype.val
  have hblocks : Matrix.fromBlocks (R M P) C Cᴴ (R M B) = (R M (P ∪ B)).submatrix e e := by
    ext i j
    cases i with
    | inl i => cases j <;> rfl
    | inr i =>
      cases j with
      | inl j => exact hM.isHermitian.apply i j
      | inr j => rfl
  dsimp only
  rw [hblocks]
  exact ⟨(hM.submatrix Subtype.val).submatrix e, Matrix.det_submatrix_equiv_self e _⟩

/- Fischer's inequality for the principal minors on two disjoint index sets. -/
private theorem disjoint_minor_le {V : Type*} [DecidableEq V] (M : Matrix V V ℝ)
    (hM : M.PosDef) (P B : Finset V) (hPB : Disjoint P B) :
    minor M (P ∪ B) ≤ minor M P * minor M B := by
  obtain ⟨hK, hdet⟩ := disjoint_block_data M hM.posSemidef P B hPB
  rw [← hdet]
  exact Matrix.fischer_det_fromBlocks_le hK

private theorem ratios {V : Type*} [Fintype V] [DecidableEq V] (K : Matrix V V ℝ)
    (hK : K.PosDef) (P A : Finset V) (hPA : P ⊆ A) (c : ℝ) :
    let full := c * minor K Pᶜ / K.det
    let part := c * minor K (A \ P) / minor K A
    let F := minor K⁻¹ P * minor K⁻¹ Aᶜ / minor K⁻¹ (P ∪ Aᶜ)
    full = part * F ∧ 1 ≤ F ∧ Real.sign full = Real.sign part ∧ |part| ≤ |full| ∧
      (part ≠ 0 → (|full| = |part| ↔ F = 1)) := by
  classical
  dsimp only
  have hp (T : Finset V) : 0 < minor K T := (hK.submatrix (e := (Subtype.val : T → V))
    Subtype.val_injective).det_pos
  have hp' (T : Finset V) : 0 < minor K⁻¹ T := by
    rw [minor_inv K hK]
    exact div_pos (hp _) hK.det_pos
  have hset : (P ∪ Aᶜ)ᶜ = A \ P := by ext j; simp [and_comm]
  have hdisj : Disjoint P Aᶜ := Finset.disjoint_left.mpr fun j hj h ↦ (mem_compl.mp h) (hPA hj)
  let F := minor K⁻¹ P * minor K⁻¹ Aᶜ / minor K⁻¹ (P ∪ Aᶜ)
  let part := c * minor K (A \ P) / minor K A
  have heq : c * minor K Pᶜ / K.det = part * F := by
    dsimp [part, F]
    rw [minor_inv K hK P, minor_inv K hK Aᶜ, minor_inv K hK (P ∪ Aᶜ), compl_compl, hset]
    field_simp [(hp A).ne', (hp (A \ P)).ne', hK.det_pos.ne']
  have hF : 1 ≤ F := (one_le_div (hp' _)).mpr (disjoint_minor_le K⁻¹ hK.inv _ _ hdisj)
  have hpos := zero_lt_one.trans_le hF
  change _ = part * F ∧ 1 ≤ F ∧ Real.sign _ = Real.sign part ∧ |part| ≤ |_| ∧
    (part ≠ 0 → (|_| = |part| ↔ F = 1))
  rw [heq, abs_mul, abs_of_pos hpos]
  refine ⟨rfl, hF, ?_, ?_, ?_⟩
  · rcases lt_trichotomy part 0 with h | h | h
    · rw [Real.sign_of_neg h, Real.sign_of_neg (mul_neg_of_neg_of_pos h hpos)]
    · simp [h]
    · rw [Real.sign_of_pos h, Real.sign_of_pos (mul_pos h hpos)]
  · simpa using mul_le_mul_of_nonneg_left hF (abs_nonneg part)
  · intro hn
    rw [← mul_one |part|, mul_assoc]
    simp [abs_ne_zero.mpr hn]

end PathInflation

open PathInflation in
/-- **Covariance path-weight inflation under conditioning.** Let $K$ be a real positive definite
precision matrix and $\Sigma=K^{-1}$. A simple path $p$ visits the vertex set $P\subseteq A$;
condition on the remaining vertices $B=V\setminus A$. Write $c$ for the signed product of the
entries of $K$ along $p$, and $\Delta(M,T)$ for the principal determinant of $M$ on $T$.
The full weight is $c\,\Delta(K,V\setminus P)/\det K$; its conditional counterpart uses the
precision block on $A$ and equals $c\,\Delta(K,A\setminus P)/\Delta(K,A)$. The former is the
latter times $F=\Delta(\Sigma,P)\Delta(\Sigma,B)/\Delta(\Sigma,P\cup B)\ge1$. Thus conditioning
preserves the sign and cannot increase the magnitude; for a nonzero weight, equality of
magnitudes is equivalent to $F=1$.

Source: A. Roverato and R. Castelo, *Path weights in concentration graphs*, Biometrika 107
(2020), no. 3, 705–722 ([DOI](https://doi.org/10.1093/biomet/asaa010)), read in
[arXiv:1907.05781v2, Theorem 5.2, p. 7](https://arxiv.org/pdf/1907.05781v2#page=7). The source
states this for $K$ supported on the graph off the diagonal; its proof does not use that
hypothesis, and this declaration omits it. No expansion of a covariance into a sum of paths is
asserted. -/
public theorem Matrix.PosDef.pathWeight_inflation {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {K : Matrix V V ℝ} (hK : K.PosDef) {x y : V} (p : G.Path x y)
    (A : Finset V) (hP : p.val.support.toFinset ⊆ A) :
    let Δ := fun (M : Matrix V V ℝ) (T : Finset V) ↦
      (M.submatrix (fun v : T ↦ v.val) Subtype.val).det
    let P := p.val.support.toFinset
    let B := Aᶜ
    let c := (-1 : ℝ) ^ p.val.length * (p.val.darts.map fun e ↦ K e.fst e.snd).prod
    let full := c * Δ K Pᶜ / K.det
    let part := c * Δ K (A \ P) / Δ K A
    let F := Δ K⁻¹ P * Δ K⁻¹ B / Δ K⁻¹ (P ∪ B)
    full = part * F ∧ 1 ≤ F ∧ Real.sign full = Real.sign part ∧ |part| ≤ |full| ∧
      (part ≠ 0 → (|full| = |part| ↔ F = 1)) :=
  ratios K hK _ A hP _
