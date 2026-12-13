/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Option
import MathlibExt.NumberTheory.QuadraticForms.FiniteFieldRepresentationNumbers

/-!
# Prescribed diagonal zeros of nonsingular symmetric matrices

Expose one diagonal entry. When its complementary principal minor is singular, the determinant
ignores that entry. Otherwise the Schur complement reduces the count to the zero fiber of a
nondegenerate quadratic form in odd dimension.
-/

namespace Matrix.SymDiagonalZeros

open Module

variable {K J : Type*} [Field K] [Fintype J] [DecidableEq J]

private abbrev V (K J : Type*) := J → K
private def box (a : K) : Matrix Unit Unit K := Matrix.of fun _ _ => a
private def border (B : Matrix J J K) (v : V K J) (a : K) :=
  Matrix.fromBlocks B (replicateCol Unit v) (replicateRow Unit v) (box a)

private theorem singular_border (B : Matrix J J K) (hB : B.det = 0) (v : V K J) (a : K) :
    (border B v a).det = (border B v 0).det := by
  classical
  let M := border B v 0
  let j : J ⊕ Unit := .inr ()
  let row₁ : J ⊕ Unit → K := Sum.elim v (fun _ => 0)
  let row₂ : J ⊕ Unit → K := Sum.elim (fun _ => 0) (fun _ => a)
  have h₁ : M.updateRow j row₁ = M := by
    ext i l; cases i <;> cases l <;>
      simp [M, j, row₁, border, box, Function.update, updateRow, replicateRow]
  have h₂ : M.updateRow j row₂ = fromBlocks B (replicateCol Unit v) 0 (box a) := by
    ext i l; cases i <;> cases l <;> simp [M, j, row₂, border, box, Function.update, updateRow]
  have h₃ : M.updateRow j (row₁ + row₂) = border B v a := by
    ext i l; cases i <;> cases l <;>
      simp [M, j, row₁, row₂, border, box, Function.update, updateRow, replicateRow]
  rw [← h₃, det_updateRow_add, h₁, h₂, det_fromBlocks_zero₂₁, hB, zero_mul, add_zero]

private noncomputable def quad (B : Matrix J J K) := B⁻¹.toBilin'.toQuadraticMap

private theorem regular_border (B : Matrix J J K) (hB : B.det ≠ 0) (v : V K J) (a : K) :
    (border B v a).det ≠ 0 ↔ a ≠ quad B v := by
  classical
  let _ : Invertible B := B.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hB)
  rw [border, det_fromBlocks₁₁, mul_ne_zero_iff, and_iff_right hB, det_unique,
    invOf_eq_nonsing_inv, Matrix.mul_assoc, ← replicateCol_mulVec]
  change a - v ⬝ᵥ (B⁻¹ *ᵥ v) ≠ 0 ↔ a ≠ (quad B) v
  rw [quad, LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin'_apply']; exact sub_ne_zero

private theorem zero_quad [Finite K] [Invertible (2 : K)] (hJ : Odd (Fintype.card J))
    (B : Matrix J J K) (hs : B.IsSymm) (hB : B.det ≠ 0) :
    Nat.card {v : V K J // quad B v = 0} = Nat.card K ^ (Fintype.card J - 1) := by
  classical
  let _ := Fintype.ofFinite K
  let Q := quad B
  have hd : finrank K (V K J) = Fintype.card J := finrank_fintype_fun_eq_card K
  have hpos : 0 < Fintype.card J := by obtain ⟨t, ht⟩ := hJ; omega
  have hinv : B⁻¹.det ≠ 0 := left_ne_zero_of_mul (by
    rw [B.det_nonsing_inv_mul_det (isUnit_iff_ne_zero.mpr hB)]; exact one_ne_zero)
  have hass : QuadraticMap.associated (R := K) Q = B⁻¹.toBilin' :=
    QuadraticMap.associated_left_inverse _ (Matrix.isSymm_toBilin'_iff_isSymm.mpr hs.inv).eq
  have hnon : (QuadraticMap.associated (R := K) Q).SeparatingLeft := by
    rw [hass]; exact (Matrix.separatingLeft_iff_det_ne_zero.mpr hinv).toBilin'
  have h := FiniteField.quadraticForm_representation_number Q hnon (hd ▸ hpos)
    (Module.finBasis K (V K J)) 0
  dsimp only at h
  have hodd : ¬Even (Fintype.card J) := by rintro ⟨a, ha⟩; obtain ⟨b, hb⟩ := hJ; omega
  simp only [hd, ite_eq_right hodd, mul_zero, quadraticChar_zero, add_zero] at h
  change Nat.card {v : V K J // Q v = 0} = _
  rw [Nat.card_eq_fintype_card (α := K)]
  exact_mod_cast h

private abbrev Extra (B : Matrix J J K) (z : Prop) :=
  {x : V K J × K // (z → x.2 = 0) ∧ (border B x.1 x.2).det ≠ 0}

private theorem border_count [Finite K] [Invertible (2 : K)]
    (hJ : Odd (Fintype.card J)) (B : Matrix J J K) (hs : B.IsSymm) :
    Nat.card (Extra B False) = Nat.card K * Nat.card (Extra B True) := by
  classical
  let _ := Fintype.ofFinite K
  let q := Nat.card K
  by_cases hB : B.det = 0
  · let T := {v : V K J // (border B v 0).det ≠ 0}
    let e : Extra B False ≃ K × T := {
      toFun := fun x => (x.val.2,
        ⟨x.val.1, fun hz => x.prop.2 ((singular_border B hB ..).trans hz)⟩)
      invFun := fun x => ⟨(x.2.val,x.1), by simp [singular_border B hB, x.2.prop]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    let d : Extra B True ≃ T := {
      toFun := fun x => ⟨x.val.1, fun hz => x.prop.2 ((singular_border B hB ..).trans hz)⟩
      invFun := fun v => ⟨(v.val,0), by simp [v.prop]⟩
      left_inv := fun x => Subtype.ext (Prod.ext rfl (x.prop.1 trivial).symm)
      right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_congr d]
  · let Q := quad B
    let e : Extra B False ≃ (V K J) × {x : K // x ≠ 0} := {
      toFun := fun x => (x.val.1, ⟨x.val.2 - Q x.val.1,
        sub_ne_zero.mpr ((regular_border B hB ..).mp x.prop.2)⟩)
      invFun := fun x => ⟨(x.1, x.2.val + Q x.1), fun h => h.elim,
        (regular_border B hB ..).mpr (by
          change x.2.val + Q x.1 ≠ Q x.1; simpa only [ne_eq, add_eq_right] using x.2.prop)⟩
      left_inv := fun x => Subtype.ext (Prod.ext rfl (sub_add_cancel ..))
      right_inv := fun x => Prod.ext rfl (Subtype.ext (add_sub_cancel_right ..)) }
    let d : Extra B True ≃ {x : V K J // Q x ≠ 0} := {
      toFun := fun x => ⟨x.val.1, by
        have h := (regular_border B hB ..).mp x.prop.2
        rw [x.prop.1 trivial] at h; exact Ne.symm h⟩
      invFun := fun x => ⟨(x.val,0), fun _ => rfl, (regular_border B hB ..).mpr x.prop.symm⟩
      left_inv := fun x => Subtype.ext (Prod.ext rfl (x.prop.1 trivial).symm)
      right_inv := fun _ => rfl }
    have hV : Nat.card (V K J) = q ^ Fintype.card J := by
      rw [Nat.card_fun, Nat.card_eq_fintype_card (α := J)]
    have hK : Nat.card {x : K // x ≠ 0} = q - 1 := by
      change (({0} : Set K)ᶜ).ncard = _
      rw [Set.ncard_compl _ (Set.toFinite _), Set.ncard_singleton]
    have hQ : Nat.card {x : V K J // Q x ≠ 0} = q ^ Fintype.card J - q ^ (Fintype.card J - 1) :=
      (Set.ncard_compl {x : V K J | Q x = 0} (Set.toFinite _)).trans
        (congrArg₂ Nat.sub hV (zero_quad hJ B hs hB))
    rw [Nat.card_congr e, Nat.card_prod, hV, hK, Nat.card_congr d, hQ]
    change _ = q * _
    have ht : Fintype.card J = (Fintype.card J - 1) + 1 := by obtain ⟨i,hi⟩ := hJ; omega
    have hp : q ^ Fintype.card J = q ^ (Fintype.card J - 1) * q := by
      conv_lhs => rw [ht, pow_succ]
    rw [hp, Nat.mul_sub_one, Nat.mul_sub]
    congr 1 <;> ac_rfl

private abbrev Corner (K : Type*) [Field K] {J : Type*} (p : J → Prop) :=
  {B : Matrix J J K // B.IsSymm ∧ ∀ j, p j → B j j = 0}

private abbrev Family (K : Type*) [Field K] {J : Type*} [Fintype J] [DecidableEq J]
    (p : J → Prop) := {B : Matrix J J K // B.IsSymm ∧ (∀ j, p j → B j j = 0) ∧ B.det ≠ 0}

private def split (p : J → Prop) (z : Prop) :
    Family K (Sum.elim p (fun _ : Unit => z)) ≃ Σ B : Corner K p, Extra B.val z := by
  let corner (A : Matrix (J ⊕ Unit) (J ⊕ Unit) K) := A.submatrix Sum.inl Sum.inl
  let col (A : Matrix (J ⊕ Unit) (J ⊕ Unit) K) := fun i => A (.inl i) (.inr ())
  let pivot (A : Matrix (J ⊕ Unit) (J ⊕ Unit) K) := A (.inr ()) (.inr ())
  have rebuild (A : Matrix (J ⊕ Unit) (J ⊕ Unit) K) (hA : A.IsSymm) :
      border (corner A) (col A) (pivot A) = A := by
    ext i j; cases i with
    | inl i => cases j <;> rfl
    | inr i => cases j with
               | inl j => exact hA.apply (.inr i) (.inl j)
               | inr j => rfl
  let pack (A : Family K (Sum.elim p (fun _ : Unit => z))) : Σ B : Corner K p, Extra B.val z :=
    ⟨⟨corner A.val, A.prop.1.submatrix _, fun j => A.prop.2.1 (.inl j)⟩,
      ⟨(col A.val, pivot A.val), A.prop.2.1 (.inr ()), by
        rw [rebuild _ A.prop.1]; exact A.prop.2.2⟩⟩
  let unpack (x : Σ B : Corner K p, Extra B.val z) : Family K (Sum.elim p (fun _ : Unit => z)) :=
    ⟨border x.1.val x.2.val.1 x.2.val.2, x.1.prop.1.fromBlocks rfl rfl,
      fun i => by cases i with
                  | inl j => exact x.1.prop.2 j
                  | inr j => exact x.2.prop.1, x.2.prop.2⟩
  exact ⟨pack, unpack, fun A => Subtype.ext (rebuild _ A.prop.1), fun _ => rfl⟩

private def reindexFamily {I : Type*} [Fintype I] [DecidableEq I] (e : J ≃ I) (p : I → Prop)
    (t : J → Prop) (ht : ∀ j, p (e j) ↔ t j) : Family K p ≃ Family K t := by
  refine (Matrix.reindex e.symm e.symm).subtypeEquiv (fun A => ?_)
  simp only [isSymm_reindex_iff, det_reindex_self]
  apply and_congr_right; intro _
  apply and_congr_left; intro _
  constructor
  · intro h j hj; exact h (e j) ((ht j).mpr hj)
  · intro h i hi; obtain ⟨j,rfl⟩ := e.surjective i; exact h j ((ht j).mp hi)

private theorem step [Finite K] [Invertible (2 : K)] {n : ℕ} (hn : Odd n)
    (S : Finset (Fin (n + 1))) (i : Fin (n + 1)) (hi : i ∉ S) :
    Nat.card (Family K (· ∈ S)) = Nat.card K * Nat.card (Family K (· ∈ insert i S)) := by
  classical
  let e : (Fin n ⊕ Unit) ≃ Fin (n + 1) :=
    ((finSuccEquiv' i).trans (Equiv.optionEquivSumPUnit _)).symm
  have he (j : Fin n) : e (.inl j) = i.succAbove j := rfl
  have hev : e (.inr ()) = i := rfl
  let p (j : Fin n) := i.succAbove j ∈ S
  let f := reindexFamily (K := K) e (· ∈ S) (Sum.elim p (fun _ : Unit => False)) (by
    rintro (j|⟨⟩)
    · exact Iff.rfl
    · simpa only [hev, Sum.elim_inr, iff_false] using hi)
  let g := reindexFamily (K := K) e (· ∈ insert i S) (Sum.elim p (fun _ : Unit => True)) (by
    rintro (j|⟨⟩)
    · simp only [he, Finset.mem_insert, Fin.succAbove_ne, false_or]; rfl
    · simp [hev])
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite (Corner K p)
  have h := border_count (K := K) (J := Fin n) (by simpa only [Fintype.card_fin] using hn)
  rw [Nat.card_congr (f.trans (split p False)), Nat.card_congr (g.trans (split p True)),
    Nat.card_sigma, Nat.card_sigma, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun B _ => h B.val B.prop.1)

private def unrestricted : Family K (fun _ : J => False) ≃
    {A : Matrix J J K // A.IsSymm ∧ IsUnit A} :=
  Equiv.subtypeEquivRight fun A => by simp [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

private def restricted (S : Finset J) : Family K (· ∈ S) ≃
    {A : Matrix J J K // A.IsSymm ∧ IsUnit A ∧ ∀ i ∈ S, A i i = 0} :=
  Equiv.subtypeEquivRight fun A => by
    simp only [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, and_comm]

end Matrix.SymDiagonalZeros

namespace Matrix

open SymDiagonalZeros

/-- **Prescribed diagonal zeros in invertible symmetric matrices.** Let $n$ be even, and fix a set
$S$ of $k$ coordinate positions in a matrix over a finite field of odd order $q$. Among the
invertible symmetric $n$-by-$n$ matrices, exactly a fraction $q^{-k}$ vanish at all diagonal
positions indexed by $S$. The other diagonal entries are unrestricted.

Source: J. B. Lewis, R. I. Liu, A. H. Morales, G. Panova, S. V. Sam and Y. X. Zhang,
*Matrices with restricted entries and $q$-analogues of permutations*, Journal of Combinatorics
2 (2011), no. 3, 355–395, [DOI](https://doi.org/10.4310/JOC.2011.v2.n3.a2), read in
[arXiv:1011.4539v3](https://arxiv.org/pdf/1011.4539v3#page=11), §3.1, Lemma 3.4, p. 11,
with Remark 3.1 on p. 10. Lemma 3.4 is stated for the first $k$ diagonal positions; its proof
explicitly observes that simultaneous row and column permutation gives the same count for any
prescribed $k$-set. -/
public theorem natCard_isSymm_isUnit_diagonal_zeros (K : Type*) [Field K] [Finite K]
    (hK : (2 : K) ≠ 0) (n : ℕ) (hn : Even n) (S : Finset (Fin n)) :
    (Nat.card K) ^ S.card * Nat.card {A : Matrix (Fin n) (Fin n) K //
      A.IsSymm ∧ IsUnit A ∧ ∀ i ∈ S, A i i = 0} =
      Nat.card {A : Matrix (Fin n) (Fin n) K // A.IsSymm ∧ IsUnit A} := by
  classical
  let _ := (isUnit_iff_ne_zero.mpr hK).invertible
  rw [← Nat.card_congr (restricted (K := K) S), ← Nat.card_congr (unrestricted (K := K))]
  induction S using Finset.induction_on with
  | empty => simp [Family]
  | @insert i S hi ih =>
    have hpos : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    have hm : Odd m := by obtain ⟨d, hd⟩ := hn; exact ⟨d-1, by omega⟩
    rw [Finset.card_insert_of_notMem hi, pow_succ, mul_assoc, ← step hm S i hi]
    exact ih

end Matrix
