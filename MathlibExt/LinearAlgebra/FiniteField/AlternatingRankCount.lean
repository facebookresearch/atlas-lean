/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Combinatorics.Enumerative.GaussianBinomial
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import MathlibExt.Combinatorics.Enumerative.SubspaceCount
import MathlibExt.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Counting alternating matrices over finite fields by rank

An alternating matrix of rank `k` is determined by its image and a nonsingular alternating
matrix in coordinates on that image. To count nonsingular matrices, fix their first row away
from the diagonal. All nonzero choices give fibers of the same size. For the first standard
coordinate, one row is free and the remaining alternating corner must be nonsingular.
-/

namespace Matrix.AltCount

open Module MathlibExt

private def Alt {ι K : Type*} [Field K] (A : Matrix ι ι K) : Prop :=
  (∀ i, A i i = 0) ∧ A.transpose = -A

private def row {J K : Type*} (A : Matrix (Unit ⊕ J) (Unit ⊕ J) K) : J → K :=
  fun j => A (.inl ()) (.inr j)

private def std (n : ℕ) (K : Type*) [Field K] : Unit ⊕ Fin n → K :=
  Sum.elim (fun _ => 1) (fun _ => 0)

private theorem alt_iff_isAlt {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (A : Matrix ι ι K) : Alt A ↔ A.toBilin'.IsAlt := by
  constructor
  · intro hA v
    rw [Matrix.toBilin'_apply, ← Fintype.sum_prod_type']
    -- Swap (i,j) and (j,i); the fixed points contribute zero by the diagonal hypothesis.
    apply Finset.sum_ninvolution Prod.swap
    · rintro ⟨i, j⟩
      change v i * A i j * v j + v j * A j i * v i = 0
      rw [show A j i = -A i j from congrFun (congrFun hA.2 i) j]
      ring
    · rintro ⟨i, j⟩ hn he
      obtain rfl : j = i := congrArg Prod.fst he
      exact hn (by simp [hA.1])
    · exact fun _ => Finset.mem_univ _
    · exact Prod.swap_swap
  · intro h
    constructor
    · intro i
      simpa using h.self_eq_zero (Pi.single i 1)
    · ext i j
      simpa using (h.neg_eq (Pi.single i 1) (Pi.single j 1)).symm

private theorem alt_iff_dotProduct {ι K : Type*} [Fintype ι] [Field K] (A : Matrix ι ι K) :
    Alt A ↔ ∀ v : ι → K, dotProduct v (A.mulVec v) = 0 := by
  classical
  rw [alt_iff_isAlt]
  change (∀ v, A.toBilin' v v = 0) ↔ _
  simp only [Matrix.toBilin'_apply']

private theorem alt_congr {ι κ K : Type*} [Fintype ι] [Field K] (A : Matrix ι ι K)
    (hA : Alt A) (P : Matrix κ ι K) : Alt (P * A * P.transpose) := by
  constructor
  · intro i
    simpa only [Matrix.mul_mul_apply, Matrix.transpose_transpose] using
      (alt_iff_dotProduct A).mp hA (P i)
  · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA.2, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_assoc]

private theorem even_of_alt_nonsing (K : Type*) [Field K] (k : ℕ) (A : Matrix (Fin k) (Fin k) K)
    (hA : Alt A) (hd : A.det ≠ 0) : Even k := by
  simpa using ((alt_iff_isAlt A).mp hA).even_finrank
    (LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr hd)

section Image

variable {K : Type*} [Field K] {n k : ℕ}

/-- A matrix with the prescribed image and a left inverse on its coordinates. -/
private theorem exists_frame (W : Submodule K (Fin n → K)) (hw : Module.finrank K W = k) :
    ∃ (P : Matrix (Fin n) (Fin k) K) (L : Matrix (Fin k) (Fin n) K),
      LinearMap.range P.mulVecLin = W ∧ L * P = 1 := by
  let e := (Module.finBasisOfFinrankEq K W hw).equivFun.symm
  let p := W.subtype.comp e.toLinearMap
  obtain ⟨l, hl⟩ := p.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (Subtype.val_injective.comp e.injective))
  refine ⟨p.toMatrix', l.toMatrix', ?_, ?_⟩
  · change LinearMap.range (Matrix.toLin' p.toMatrix') = W
    rw [Matrix.toLin'_toMatrix']
    change LinearMap.range (W.subtype.comp e.toLinearMap) = W
    rw [LinearMap.range_comp_of_range_eq_top _ e.range, Submodule.range_subtype]
  · rw [← LinearMap.toMatrix'_comp, hl, LinearMap.toMatrix'_id]

private theorem compress_expand (P : Matrix (Fin n) (Fin k) K) (L : Matrix (Fin k) (Fin n) K)
    (hLP : L * P = 1) (X : Matrix (Fin k) (Fin k) K) :
    L * (P * X * P.transpose) * L.transpose = X := by
  have ht : P.transpose * L.transpose = 1 := by
    simpa only [transpose_mul, transpose_one] using congrArg transpose hLP
  calc
    _ = (L * P) * X * (P.transpose * L.transpose) := by simp only [Matrix.mul_assoc]
    _ = X := by rw [hLP, ht, Matrix.one_mul, Matrix.mul_one]

private theorem expand_compress (P : Matrix (Fin n) (Fin k) K) (L : Matrix (Fin k) (Fin n) K)
    (hLP : L * P = 1) (A : Matrix (Fin n) (Fin n) K) (ha : Alt A)
    (hr : LinearMap.range A.mulVecLin = LinearMap.range P.mulVecLin) :
    P * (L * A * L.transpose) * P.transpose = A := by
  have h : P * L * A = A := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    have hx : A *ᵥ x ∈ LinearMap.range P.mulVecLin := hr ▸ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hx
    change P *ᵥ y = A *ᵥ x at hy
    change (P * L * A) *ᵥ x = A *ᵥ x
    rw [← mulVec_mulVec, ← hy, mulVec_mulVec, Matrix.mul_assoc, hLP, Matrix.mul_one]
  have ht : A * (P * L).transpose = A := by
    simpa only [transpose_mul, ha.2, Matrix.neg_mul, neg_inj] using congrArg transpose h
  calc
    _ = (P * L * A) * (P * L).transpose := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = A := by rw [h, ht]

/-- Expansion has the whole prescribed image precisely for nonsingular coordinate matrices. -/
private theorem range_expand (P : Matrix (Fin n) (Fin k) K) (L : Matrix (Fin k) (Fin n) K)
    (hLP : L * P = 1) (X : Matrix (Fin k) (Fin k) K) :
    LinearMap.range (P * X * P.transpose).mulVecLin = LinearMap.range P.mulVecLin ↔
      X.det ≠ 0 := by
  have hleft (x : Fin k → K) : L *ᵥ (P *ᵥ x) = x := by rw [mulVec_mulVec, hLP, one_mulVec]
  have hinj : Function.Injective P.mulVec := Function.LeftInverse.injective hleft
  have ht : P.transpose * L.transpose = 1 := by
    simpa only [transpose_mul, transpose_one] using congrArg transpose hLP
  have hsurj := mulVec_surjective_iff_exists_right_inverse.mpr ⟨_, ht⟩
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← mulVec_surjective_iff_isUnit]
  constructor
  · intro h y
    have hy : P *ᵥ y ∈ LinearMap.range (P * X * P.transpose).mulVecLin := by
      rw [h]; exact ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := hy
    exact ⟨P.transpose *ᵥ z, hinj (by simpa only [mulVecLin_apply, ← mulVec_mulVec] using hz)⟩
  · intro h
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      exact ⟨X *ᵥ (P.transpose *ᵥ z), by simp only [mulVecLin_apply, ← mulVec_mulVec]⟩
    · rintro _ ⟨y, rfl⟩
      obtain ⟨v, hv⟩ := h y
      obtain ⟨z, hz⟩ := hsurj v
      exact ⟨z, by simp only [mulVecLin_apply, ← mulVec_mulVec, hz, hv]⟩

private theorem image_count (K : Type*) [Field K] (n k : ℕ) (W : Submodule K (Fin n → K))
    (hw : Module.finrank K W = k) :
    Nat.card {A : Matrix (Fin n) (Fin n) K // Alt A ∧ LinearMap.range A.mulVecLin = W} =
      Nat.card {X : Matrix (Fin k) (Fin k) K // Alt X ∧ X.det ≠ 0} := by
  obtain ⟨P, L, hW, hLP⟩ := exists_frame W hw
  apply Nat.card_congr
  refine {
    toFun := fun ⟨A, ha, hr⟩ ↦ ⟨L * A * L.transpose, alt_congr A ha L, ?_⟩
    invFun := fun ⟨X, hx, hd⟩ ↦ ⟨P * X * P.transpose, alt_congr X hx P, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · apply (range_expand P L hLP _).mp
    rw [expand_compress P L hLP A ha (hr.trans hW.symm), hr, hW]
  · exact ((range_expand P L hLP X).mpr hd).trans hW
  · rintro ⟨A, ha, hr⟩
    exact Subtype.ext (expand_compress P L hLP A ha (hr.trans hW.symm))
  · rintro ⟨X, hx, hd⟩
    exact Subtype.ext (compress_expand P L hLP X)

end Image

section FirstRow

variable {J K : Type*} [Fintype J] [DecidableEq J] [Field K]

private theorem row_ne_zero (A : Matrix (Unit ⊕ J) (Unit ⊕ J) K) (ha : Alt A)
    (hd : A.det ≠ 0) : row A ≠ 0 := by
  intro h
  apply hd (det_eq_zero_of_row_eq_zero (.inl ()) ?_)
  rintro (⟨⟩ | j)
  · exact ha.1 _
  · exact congrFun h j

omit [Fintype J] [DecidableEq J] in
/-- Extend the isomorphism of lines sending `u` to `v` to the whole space. -/
private theorem exists_row_equiv (u v : J → K) (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ e : (J → K) ≃ₗ[K] (J → K), e u = v := by
  let a := LinearEquiv.toSpanNonzeroSingleton K (J → K) u hu
  let b := LinearEquiv.toSpanNonzeroSingleton K (J → K) v hv
  obtain ⟨e, he⟩ := Submodule.exists_linearEquiv_restrict_eq (a.symm.trans b)
  refine ⟨e, ?_⟩
  have h := (he (a 1)).symm
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at h
  simpa [a, b] using h

private noncomputable def rowBlock (e : (J → K) ≃ₗ[K] (J → K)) :
    Matrix (Unit ⊕ J) (Unit ⊕ J) K :=
  fromBlocks 1 0 0 (LinearMap.toMatrix' e.toLinearMap)

private theorem rowBlock_inv_mul (e : (J → K) ≃ₗ[K] (J → K)) :
    rowBlock e.symm * rowBlock e = 1 := by
  simp [rowBlock, fromBlocks_multiply, ← LinearMap.toMatrix'_comp]

private theorem rowBlock_det_ne_zero (e : (J → K) ≃ₗ[K] (J → K)) :
    (rowBlock e).det ≠ 0 := by
  intro h
  simpa [det_mul, h] using congrArg Matrix.det (rowBlock_inv_mul e)

private theorem row_congr_apply (e : (J → K) ≃ₗ[K] (J → K))
    (A : Matrix (Unit ⊕ J) (Unit ⊕ J) K) :
    row (rowBlock e * A * (rowBlock e).transpose) = e (row A) := by
  change _ = e.toLinearMap (row A)
  rw [← LinearMap.toMatrix'_mulVec e.toLinearMap (row A)]
  funext j
  simp [row, rowBlock, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
    mulVec, dotProduct, mul_comm]

private theorem row_congr_cancel (e : (J → K) ≃ₗ[K] (J → K))
    (A : Matrix (Unit ⊕ J) (Unit ⊕ J) K) :
    rowBlock e.symm * (rowBlock e * A * (rowBlock e).transpose) *
      (rowBlock e.symm).transpose = A := by
  calc
    _ = (rowBlock e.symm * rowBlock e) * A * (rowBlock e.symm * rowBlock e).transpose := by
      simp only [transpose_mul, mul_assoc]
    _ = A := by simp [rowBlock_inv_mul]

private theorem row_count
    (u v : J → K) (hu : u ≠ 0) (hv : v ≠ 0) :
    Nat.card {A : Matrix (Unit ⊕ J) (Unit ⊕ J) K // Alt A ∧ A.det ≠ 0 ∧ row A = u} =
      Nat.card {A : Matrix (Unit ⊕ J) (Unit ⊕ J) K // Alt A ∧ A.det ≠ 0 ∧ row A = v} := by
  obtain ⟨e, he⟩ := exists_row_equiv u v hu hv
  let fiber (w : J → K) :=
    {A : Matrix (Unit ⊕ J) (Unit ⊕ J) K // Alt A ∧ A.det ≠ 0 ∧ row A = w}
  let transport {w z : J → K} (g : (J → K) ≃ₗ[K] (J → K)) (hg : g w = z)
      (a : fiber w) : fiber z :=
    ⟨rowBlock g * a.val * (rowBlock g).transpose, alt_congr _ a.property.1 _,
      by simp [det_mul, rowBlock_det_ne_zero, a.property.2.1],
      by rw [row_congr_apply, a.property.2.2, hg]⟩
  apply Nat.card_congr
  exact { toFun := transport e he
          invFun := transport e.symm (e.symm_apply_eq.mpr he.symm)
          left_inv := fun a => Subtype.ext (row_congr_cancel e a.val)
          right_inv := fun a => Subtype.ext (row_congr_cancel e.symm a.val) }

end FirstRow

section StandardRow

private abbrev Idx (n : ℕ) := Unit ⊕ (Unit ⊕ Fin n)

variable {n : ℕ} {K : Type*} [Field K]

private def pack (u : Fin n → K) (C : Matrix (Fin n) (Fin n) K) : Matrix (Idx n) (Idx n) K
  | .inl _, .inl _ => 0
  | .inl _, .inr (.inl _) => 1
  | .inl _, .inr (.inr _) => 0
  | .inr (.inl _), .inl _ => -1
  | .inr (.inl _), .inr (.inl _) => 0
  | .inr (.inl _), .inr (.inr j) => u j
  | .inr (.inr _), .inl _ => 0
  | .inr (.inr i), .inr (.inl _) => -u i
  | .inr (.inr i), .inr (.inr j) => C i j

private theorem skew_entry {ι : Type*} {A : Matrix ι ι K} (h : Alt A) (i j : ι) :
    A j i = -A i j := congrFun (congrFun h.2 i) j

private theorem alt_pack (u : Fin n → K) {C : Matrix (Fin n) (Fin n) K} (h : Alt C) :
    Alt (pack u C) := by
  constructor
  · rintro (x | (y | i)) <;> first | rfl | exact h.1 i
  · apply Matrix.ext
    rintro (x | (y | i)) (x' | (y' | j)) <;>
      first | exact skew_entry h _ _ | simp [transpose_apply, pack]

private theorem row_pack (u : Fin n → K) (C : Matrix (Fin n) (Fin n) K) :
    row (pack u C) = std n K := by
  funext j
  cases j <;> rfl

private theorem det_pack (u : Fin n → K) (C : Matrix (Fin n) (Fin n) K) :
    (pack u C).det = C.det := by
  let a : Idx n := .inl ()
  let b : Idx n := .inr (.inl ())
  -- Swapping the first two columns leaves two nested block triangular matrices.
  let v : Matrix (Unit ⊕ Fin n) Unit K := fun i _ => Sum.elim (fun _ => 0) (fun k => -u k) i
  let w : Matrix Unit (Fin n) K := fun _ j => u j
  have hs : (pack u C).submatrix id (Equiv.swap a b) =
      fromBlocks (1 : Matrix Unit Unit K) 0 v (fromBlocks (-1 : Matrix Unit Unit K) w 0 C) := by
    apply Matrix.ext
    rintro (⟨⟩ | (⟨⟩ | i)) (⟨⟩ | (⟨⟩ | j)) <;>
      simp [a, b, submatrix_apply, Equiv.swap_apply_def, pack, fromBlocks, v, w]
  have hd := det_permute' (Equiv.swap a b) (pack u C)
  rw [hs, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁] at hd
  simpa [a, b, det_unique] using hd.symm

private def tailRow (A : Matrix (Idx n) (Idx n) K) (j : Fin n) :=
  A (.inr (.inl ())) (.inr (.inr j))

private def corner (A : Matrix (Idx n) (Idx n) K) : Matrix (Fin n) (Fin n) K :=
  fun i j => A (.inr (.inr i)) (.inr (.inr j))

private theorem pack_parts {A : Matrix (Idx n) (Idx n) K} (h : Alt A) (hr : row A = std n K) :
    pack (tailRow A) (corner A) = A := by
  have h₁ : A (.inl ()) (.inr (.inl ())) = 1 := congrFun hr (.inl ())
  have h₀ (j : Fin n) : A (.inl ()) (.inr (.inr j)) = 0 := congrFun hr (.inr j)
  apply Matrix.ext
  rintro (⟨⟩ | (⟨⟩ | i)) (⟨⟩ | (⟨⟩ | j))
  · exact (h.1 _).symm
  · exact h₁.symm
  · exact (h₀ _).symm
  · rw [skew_entry h (.inl ()) (.inr (.inl ())), h₁]; rfl
  · exact (h.1 _).symm
  · rfl
  · rw [skew_entry h (.inl ()) (.inr (.inr i)), h₀, neg_zero]; rfl
  · exact (skew_entry h _ _).symm
  · rfl

private theorem std_count (K : Type*) [Field K] (n : ℕ) :
    Nat.card {A : Matrix (Unit ⊕ (Unit ⊕ Fin n)) (Unit ⊕ (Unit ⊕ Fin n)) K //
      Alt A ∧ A.det ≠ 0 ∧ row A = std n K} =
      Nat.card K ^ n * Nat.card {C : Matrix (Fin n) (Fin n) K // Alt C ∧ C.det ≠ 0} := by
  let e : {A : Matrix (Idx n) (Idx n) K // Alt A ∧ A.det ≠ 0 ∧ row A = std n K} ≃
      (Fin n → K) × {C : Matrix (Fin n) (Fin n) K // Alt C ∧ C.det ≠ 0} := {
    toFun := fun ⟨A, h, hd, hr⟩ => ⟨tailRow A, corner A, ⟨fun i => h.1 _,
      Matrix.ext (fun i j => skew_entry h _ _)⟩, by
        rwa [← det_pack (tailRow A), pack_parts h hr]⟩
    invFun := fun ⟨u, C, h, hd⟩ => ⟨pack u C, alt_pack u h, (det_pack u C) ▸ hd, row_pack u C⟩
    left_inv := fun ⟨_, h, _, hr⟩ => Subtype.ext (pack_parts h hr)
    right_inv := fun ⟨_, _, _, _⟩ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_fun, Nat.card_fin]

end StandardRow

private abbrev ND (ι K : Type*) [Fintype ι] [DecidableEq ι] [Field K] :=
  {A : Matrix ι ι K // Alt A ∧ A.det ≠ 0}

private theorem alt_reindex_imp {ι κ K : Type*} [Field K] (e : ι ≃ κ) (A : Matrix ι ι K)
    (h : Alt A) : Alt (reindex e e A) := by
  refine ⟨fun j => h.1 _, ?_⟩
  rw [transpose_reindex, h.2]
  rfl

private theorem alt_reindex {ι κ K : Type*} [Field K] (e : ι ≃ κ) (A : Matrix ι ι K) :
    Alt (reindex e e A) ↔ Alt A :=
  ⟨fun h => by simpa using alt_reindex_imp e.symm _ h, alt_reindex_imp e _⟩

private theorem nd_reindex {ι κ K : Type*} [Field K] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) : Nat.card (ND ι K) = Nat.card (ND κ K) :=
  Nat.card_congr ((reindex e e).subtypeEquiv (fun A => by
    change (Alt A ∧ A.det ≠ 0) ↔ (Alt (reindex e e A) ∧ (reindex e e A).det ≠ 0)
    rw [alt_reindex, det_reindex_self]))

private theorem sum_rows (K J : Type*) [Field K] [Finite K] [Fintype J] [DecidableEq J] (c : ℕ)
    (hc : ∀ u : J → K, u ≠ 0 → Nat.card {A : Matrix (Unit ⊕ J) (Unit ⊕ J) K //
        Alt A ∧ A.det ≠ 0 ∧ row A = u} = c) :
    Nat.card (ND (Unit ⊕ J) K) = (Nat.card K ^ Fintype.card J - 1) * c := by
  classical
  let U := {u : J → K // u ≠ 0}
  let F (a : ND (Unit ⊕ J) K) : U := ⟨row a.val, row_ne_zero _ a.2.1 a.2.2⟩
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype U := Fintype.ofFinite U
  have hF (u : U) : Nat.card {a : ND (Unit ⊕ J) K // F a = u} = c := by
    rw [← hc _ u.property]
    apply Nat.card_congr
    exact {
      toFun := fun a => ⟨a.val.val, a.val.property.1, a.val.property.2, congrArg Subtype.val a.2⟩
      invFun := fun a => ⟨⟨a.val, a.property.1, a.property.2.1⟩, Subtype.ext a.property.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hU : Nat.card U = Nat.card K ^ Fintype.card J - 1 := by
    simp [U, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv F), Nat.card_sigma,
    Finset.sum_const_nat (fun u _ => hF u), Finset.card_univ, Fintype.card_eq_nat_card, hU]

private theorem full_recurrence (K : Type*) [Field K] [Finite K] (n : ℕ) :
    Nat.card (ND (Fin (n + 2)) K) =
      (Nat.card K ^ (n + 1) - 1) * (Nat.card K ^ n * Nat.card (ND (Fin n) K)) := by
  classical
  let e : Fin (n + 2) ≃ Unit ⊕ (Unit ⊕ Fin n) := Fintype.equivOfCardEq (by simp; omega)
  have hstd : std n K ≠ 0 := fun h => one_ne_zero (congrFun h (.inl ()))
  rw [nd_reindex (K := K) e]
  have h := sum_rows K (Unit ⊕ Fin n) _ fun u hu =>
    (row_count _ _ hu hstd).trans (std_count K n)
  simpa only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Nat.add_comm 1] using h

private theorem full_count (K : Type*) [Field K] [Finite K] (r : ℕ) :
    Nat.card (ND (Fin (2 * r)) K) = Nat.card K ^ (r * (r - 1)) *
      ∏ i ∈ Finset.range r, (Nat.card K ^ (2 * i + 1) - 1) := by
  induction r with
  | zero =>
    have : Nonempty (ND (Fin 0) K) := ⟨⟨0, ⟨(fun i => Fin.elim0 i), Subsingleton.elim ..⟩,
      by simp⟩⟩
    simp [Nat.card_unique]
  | succ r ih =>
    have he : (r + 1) * (r + 1 - 1) = 2 * r + r * (r - 1) := by
      cases r with
      | zero => rfl
      | succ r => simp only [Nat.add_sub_cancel]; ring
    rw [show 2 * (r + 1) = 2 * r + 2 by omega, full_recurrence, ih, Finset.prod_range_succ, he,
      pow_add (Nat.card K) (2 * r) (r * (r - 1))]
    ac_rfl

private theorem split_image (K : Type*) [Field K] [Finite K] (n k : ℕ) :
    Nat.card {A : Matrix (Fin n) (Fin n) K // Alt A ∧ A.rank = k} =
      gaussBinom (Nat.card K) n k * Nat.card (ND (Fin k) K) := by
  classical
  let S := {A : Matrix (Fin n) (Fin n) K // Alt A ∧ A.rank = k}
  let T := {W : Submodule K (Fin n → K) // finrank K W = k}
  let F (A : S) : T := ⟨LinearMap.range A.val.mulVecLin, A.property.2⟩
  let _ : Fintype T := Fintype.ofFinite T
  have hF (W : T) : Nat.card {A : S // F A = W} = Nat.card (ND (Fin k) K) := by
    rw [← image_count K n k _ W.property]
    apply Nat.card_congr
    exact {
      toFun := fun A => ⟨A.val.val, A.val.property.1, congrArg Subtype.val A.2⟩
      invFun := fun A => ⟨⟨A.val, A.2.1, (show finrank K (LinearMap.range A.val.mulVecLin) = k by
        rw [A.2.2]; exact W.2)⟩, Subtype.ext A.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change Nat.card S = _
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv F), Nat.card_sigma,
    Finset.sum_const_nat (fun W _ => hF W), Finset.card_univ, Fintype.card_eq_nat_card]
  simpa only [Module.finrank_fin_fun] using congrArg (· * Nat.card (ND (Fin k) K))
    (Submodule.card_submodule_finrank_eq_gaussBinom K (Fin n → K) k)

end Matrix.AltCount

namespace Matrix

open MathlibExt AltCount

/-- **Number of alternating matrices with prescribed even rank.** Let $K$ be a finite field of
order $q$, and let $n,r$ be nonnegative integers. Among $n\times n$ matrices over $K$ with
zero diagonal and $A^T=-A$, the number with rank $2r$ is
$\binom{n}{2r}_q\,q^{r(r-1)}\prod_{i=1}^r(q^{2i-1}-1)$. The count is zero if $2r>n$ and is
one if $r=0$. In characteristic two the zero-diagonal condition is still required.

Source: J. Fulman and L. Goldstein, *Stein's method and the rank distribution of random matrices
over finite fields*, Annals of Probability 43 (2015), 1274–1314,
[DOI](https://doi.org/10.1214/13-AOP889), read in
[arXiv:1211.0504v4](https://arxiv.org/pdf/1211.0504v4), §5, (24), p. 18, and (27), p. 22.
They give the rank counts for symmetric matrices with zero diagonal in characteristic two
and state that the same counts apply to skew-symmetric matrices in odd characteristic.
The Gaussian-binomial form, including ranks beyond the dimension, is derived here. -/
public theorem natCard_alternating_rank_two_mul (K : Type*) [Field K] [Finite K] (n r : ℕ) :
    Nat.card {A : Matrix (Fin n) (Fin n) K //
      ((∀ i, A i i = 0) ∧ A.transpose = -A) ∧ A.rank = 2 * r} =
        gaussBinom (Nat.card K) n (2 * r) * (Nat.card K ^ (r * (r - 1)) *
          ∏ i ∈ Finset.range r, (Nat.card K ^ (2 * i + 1) - 1)) :=
  (split_image K n (2 * r)).trans (congrArg _ (full_count K r))

/-- **No alternating matrices of odd rank over a finite field.** For natural numbers $n,r$
there are no $n\times n$ matrices over a finite field with zero diagonal, $A^T=-A$, and
rank $2r+1$. This includes fields of characteristic two.

Source: J. Fulman and L. Goldstein, *Stein's method and the rank distribution of random matrices
over finite fields*, Annals of Probability 43 (2015), 1274–1314,
[DOI](https://doi.org/10.1214/13-AOP889), read in
[arXiv:1211.0504v4](https://arxiv.org/pdf/1211.0504v4), §5, (24), p. 18, and (27), p. 22.
Their rank distributions are supported on even ranks. The proof is given here. -/
public theorem natCard_alternating_rank_two_mul_add_one (K : Type*) [Field K] [Finite K]
    (n r : ℕ) : Nat.card {A : Matrix (Fin n) (Fin n) K //
      ((∀ i, A i i = 0) ∧ A.transpose = -A) ∧ A.rank = 2 * r + 1} = 0 := by
  have : IsEmpty (ND (Fin (2 * r + 1)) K) := ⟨fun A => by
    obtain ⟨t, ht⟩ := even_of_alt_nonsing K _ A.val A.2.1 A.2.2
    omega⟩
  have hz : Nat.card (ND (Fin (2 * r + 1)) K) = 0 := Nat.card_of_isEmpty
  exact (split_image K n (2 * r + 1)).trans (by rw [hz, mul_zero])

end Matrix
