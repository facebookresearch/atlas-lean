/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Algebra.Homology.TensorCochainCoherence
public import MathlibExt.RingTheory.DifferentialGraded.TensorPowers

/-!
# Degree-one insertions in tensor powers

A homogeneous degree-one cochain from `T` to `T ⊗ T` inserts a factor at each
slot of a finite left-associated tensor power. Earlier slots are obtained by
tensoring the insertion with the degree-zero identity on the final factor.

Two disjoint insertions cancel with their Koszul signs and index shift.
Anticoassociativity gives the adjacent-slot cancellation. The internal Hom
differential of each insertion is computed from that of the binary cochain.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace CochainComplex

variable {R : Type*} [CommRing R]

variable [∀ (X₁ X₂ : GradedObject ℤ (ModuleCat R)), GradedObject.HasTensor X₁ X₂]
variable [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
variable [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]


/-- Insert a degree-one cochain in the final slot of a left-associated tensor
power. -/
noncomputable def tensorPowInsertLast
    (T : CochainComplex (ModuleCat R) ℤ)
    (f : HomComplex.Cochain T (HomologicalComplex.tensorObj T T) 1)
    (n : ℕ) :
    HomComplex.Cochain (tensorPowObj T (n + 1)) (tensorPowObj T (n + 2)) 1 :=
  (HomComplex.Cochain.tensor
      (HomComplex.Cochain.ofHom (𝟙 (tensorPowObj T n))) f).comp
    (HomComplex.Cochain.ofHom
      (HomologicalComplex.associator (tensorPowObj T n) T T).inv)
    (by omega)

/-- Extend a degree-one map between consecutive tensor powers across one
unchanged final factor. -/
noncomputable def tensorPowInsertPrefix
    (T : CochainComplex (ModuleCat R) ℤ) (n : ℕ)
    (g : HomComplex.Cochain (tensorPowObj T (n + 1))
      (tensorPowObj T (n + 2)) 1) :
    HomComplex.Cochain (tensorPowObj T (n + 2))
      (tensorPowObj T (n + 3)) 1 := by
  change HomComplex.Cochain
    (HomologicalComplex.tensorObj (tensorPowObj T (n + 1)) T)
    (HomologicalComplex.tensorObj (tensorPowObj T (n + 2)) T) 1
  exact HomComplex.Cochain.tensorRightId g T

omit [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
    GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃] in
/-- Extending an insertion across a final factor is the generic
degree-preserving right-identity tensor operation. -/
@[simp]
theorem tensorPowInsertPrefix_eq_tensorRightId
    (T : CochainComplex (ModuleCat R) ℤ) (n : ℕ)
    (g : HomComplex.Cochain (tensorPowObj T (n + 1))
      (tensorPowObj T (n + 2)) 1) :
    tensorPowInsertPrefix T n g =
      HomComplex.Cochain.tensorRightId g T := by
  rfl

/-- Two degree-one cochains acting in a prefix and a newly appended tensor
factor cancel after reversing their order. -/
private theorem tensor_degree_one_last_disjoint_cancel
    {P Q T : CochainComplex (ModuleCat R) ℤ}
    (a : HomComplex.Cochain P Q 1)
    (f : HomComplex.Cochain T (HomologicalComplex.tensorObj T T) 1) :
    (HomComplex.Cochain.tensor a
        (HomComplex.Cochain.ofHom (𝟙 T))).comp
      ((HomComplex.Cochain.tensor
          (HomComplex.Cochain.ofHom (𝟙 Q)) f).comp
        (HomComplex.Cochain.ofHom
          (HomologicalComplex.associator Q T T).inv)
        (add_zero 1))
      (show (1 : ℤ) + 1 = 2 by rfl) +
    ((HomComplex.Cochain.tensor
        (HomComplex.Cochain.ofHom (𝟙 P)) f).comp
      (HomComplex.Cochain.ofHom
        (HomologicalComplex.associator P T T).inv)
      (add_zero 1)).comp
      (HomComplex.Cochain.tensor
        (HomComplex.Cochain.tensor a
          (HomComplex.Cochain.ofHom (𝟙 T)))
        (HomComplex.Cochain.ofHom (𝟙 T)))
      (show (1 : ℤ) + 1 = 2 by rfl) = 0 := by
  have hFirst :
      (HomComplex.Cochain.tensor a
          (HomComplex.Cochain.ofHom (𝟙 T))).comp
        ((HomComplex.Cochain.tensor
            (HomComplex.Cochain.ofHom (𝟙 Q)) f).comp
          (HomComplex.Cochain.ofHom
            (HomologicalComplex.associator Q T T).inv)
          (add_zero 1))
        (show (1 : ℤ) + 1 = 2 by rfl) =
      -((HomComplex.Cochain.tensor a f).comp
        (HomComplex.Cochain.ofHom
          (HomologicalComplex.associator Q T T).inv)
        (add_zero 2)) := by
    rw [← HomComplex.Cochain.comp_assoc_of_third_is_zero_cochain]
    rw [HomComplex.Cochain.tensor_comp_tensor]
    simp only [one_mul, Int.negOnePow_one, Units.neg_smul,
      one_smul,
      HomComplex.Cochain.comp_id, HomComplex.Cochain.id_comp,
      HomComplex.Cochain.neg_comp]
  have hAssoc :
      (HomComplex.Cochain.ofHom
          (HomologicalComplex.associator P T T).inv).comp
        ((HomComplex.Cochain.tensor
            (HomComplex.Cochain.tensor a
              (HomComplex.Cochain.ofHom (𝟙 T)))
            (HomComplex.Cochain.ofHom (𝟙 T))).comp
          (HomComplex.Cochain.ofHom
            (HomologicalComplex.associator Q T T).hom)
          (add_zero 1))
        (zero_add 1) =
      HomComplex.Cochain.tensor a
        (HomComplex.Cochain.tensor
          (HomComplex.Cochain.ofHom (𝟙 T))
          (HomComplex.Cochain.ofHom (𝟙 T))) := by
    rw [HomComplex.Cochain.tensor_assoc]
    rw [← HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain]
    rw [← HomComplex.Cochain.ofHom_comp]
    rw [Iso.inv_hom_id]
    rw [HomComplex.Cochain.id_comp]
  have hAssocInvRaw :=
    congrArg
      (fun z => z.comp
        (HomComplex.Cochain.ofHom
          (HomologicalComplex.associator Q T T).inv)
        (add_zero 1))
      hAssoc
  have hAssocInv :
      (HomComplex.Cochain.ofHom
          (HomologicalComplex.associator P T T).inv).comp
        (HomComplex.Cochain.tensor
          (HomComplex.Cochain.tensor a
            (HomComplex.Cochain.ofHom (𝟙 T)))
          (HomComplex.Cochain.ofHom (𝟙 T)))
        (zero_add 1) =
      (HomComplex.Cochain.tensor a
        (HomComplex.Cochain.tensor
          (HomComplex.Cochain.ofHom (𝟙 T))
          (HomComplex.Cochain.ofHom (𝟙 T)))).comp
        (HomComplex.Cochain.ofHom
          (HomologicalComplex.associator Q T T).inv)
        (add_zero 1) := by
    simpa only [
      HomComplex.Cochain.comp_assoc_of_third_is_zero_cochain,
      HomComplex.Cochain.comp_assoc_of_second_is_zero_cochain,
      ← HomComplex.Cochain.ofHom_comp,
      Iso.hom_inv_id,
      HomComplex.Cochain.comp_id] using hAssocInvRaw
  have hSecond :
      ((HomComplex.Cochain.tensor
          (HomComplex.Cochain.ofHom (𝟙 P)) f).comp
        (HomComplex.Cochain.ofHom
          (HomologicalComplex.associator P T T).inv)
        (add_zero 1)).comp
        (HomComplex.Cochain.tensor
          (HomComplex.Cochain.tensor a
            (HomComplex.Cochain.ofHom (𝟙 T)))
          (HomComplex.Cochain.ofHom (𝟙 T)))
        (show (1 : ℤ) + 1 = 2 by rfl) =
      (HomComplex.Cochain.tensor a f).comp
        (HomComplex.Cochain.ofHom
          (HomologicalComplex.associator Q T T).inv)
        (add_zero 2) := by
    rw [HomComplex.Cochain.comp_assoc_of_second_is_zero_cochain]
    rw [hAssocInv]
    rw [← HomComplex.Cochain.comp_assoc_of_third_is_zero_cochain]
    rw [HomComplex.Cochain.tensor_comp_tensor]
    rw [HomComplex.Cochain.tensor_ofHom_id_id T T]
    simp only [add_zero, zero_mul, Int.negOnePow_zero, one_smul,
      HomComplex.Cochain.id_comp, HomComplex.Cochain.comp_id]
  rw [hFirst, hSecond, neg_add_cancel]

/-- Insert a degree-one cochain at a specified slot of a finite tensor power.
Slots are numbered from the left. -/
noncomputable def tensorPowInsert
    (T : CochainComplex (ModuleCat R) ℤ)
    (f : HomComplex.Cochain T (HomologicalComplex.tensorObj T T) 1) :
    ∀ (n : ℕ), Fin (n + 1) →
      HomComplex.Cochain (tensorPowObj T (n + 1)) (tensorPowObj T (n + 2)) 1
  | 0, _ => tensorPowInsertLast T f 0
  | n + 1, k =>
      if h : k.val = n + 1 then
        tensorPowInsertLast T f (n + 1)
      else
        tensorPowInsertPrefix T n (tensorPowInsert T f n ⟨k.val, by omega⟩)

/-- Insertion at the final slot is the explicit last-slot insertion. -/
@[simp]
theorem tensorPowInsert_last
    (T : CochainComplex (ModuleCat R) ℤ)
    (f : HomComplex.Cochain T (HomologicalComplex.tensorObj T T) 1)
    (n : ℕ) :
    tensorPowInsert T f n (Fin.last n) = tensorPowInsertLast T f n := by
  cases n with
  | zero => rfl
  | succ n =>
      rw [tensorPowInsert]
      split
      · rfl
      · rename_i h
        exact False.elim (h rfl)

/-- An insertion strictly before the final slot is the corresponding prefix
insertion tensored with the degree-zero identity on the last factor. -/
@[simp]
theorem tensorPowInsert_castSucc
    (T : CochainComplex (ModuleCat R) ℤ)
    (f : HomComplex.Cochain T (HomologicalComplex.tensorObj T T) 1)
    (n : ℕ) (k : Fin (n + 1)) :
    tensorPowInsert T f (n + 1) k.castSucc =
      tensorPowInsertPrefix T n (tensorPowInsert T f n k) := by
  have hklt := k.is_lt
  rw [tensorPowInsert]
  split
  · rename_i h
    change k.val = n + 1 at h
    omega
  · rename_i h
    have hfin : (⟨k.castSucc.val, by omega⟩ : Fin (n + 1)) = k := Fin.ext rfl
    rw [hfin]

set_option maxHeartbeats 800000 in
-- Normalizing the three dependent tensor-power endpoint transports exceeds the default budget.
/-- The recursive prefix extension satisfies the generic last-slot disjoint
cancellation in consecutive tensor powers. -/
theorem tensorPowInsertPrefix_last_disjoint
    (T : CochainComplex (ModuleCat R) ℤ)
    (f : HomComplex.Cochain T (HomologicalComplex.tensorObj T T) 1)
    (n : ℕ)
    (g : HomComplex.Cochain (tensorPowObj T (n + 1))
      (tensorPowObj T (n + 2)) 1) :
    (tensorPowInsertPrefix T n g).comp
        (tensorPowInsertLast T f (n + 2))
        (show (1 : ℤ) + 1 = 2 by rfl) +
      (tensorPowInsertLast T f (n + 1)).comp
        (tensorPowInsertPrefix T (n + 1)
          (tensorPowInsertPrefix T n g))
        (show (1 : ℤ) + 1 = 2 by rfl) = 0 := by
  set_option backward.isDefEq.respectTransparency false in
    simpa only [tensorPowInsertPrefix_eq_tensorRightId,
      HomComplex.Cochain.tensorRightId_one, tensorPowInsertLast] using
      tensor_degree_one_last_disjoint_cancel g f

/-- Two degree-one insertions in tensor slots separated by at least one
factor cancel after reversing their order and shifting the later index. -/
theorem tensorPowInsert_upperDisjoint
    (T : CochainComplex (ModuleCat R) ℤ)
    (f : HomComplex.Cochain T (HomologicalComplex.tensorObj T T) 1)
    (n : ℕ) (a : Fin (n + 1)) (b : Fin (n + 2))
    (hfar : a.val + 2 ≤ b.val) :
    (tensorPowInsert T f n a).comp
        (tensorPowInsert T f (n + 1) b)
        (show (1 : ℤ) + 1 = 2 by rfl) +
      (tensorPowInsert T f n ⟨b.val - 1, by
        have _ha := a.is_lt
        have _hb := b.is_lt
        omega⟩).comp
        (tensorPowInsert T f (n + 1) a.castSucc)
        (show (1 : ℤ) + 1 = 2 by rfl) = 0 := by
  induction n with
  | zero =>
      have ha := a.is_lt
      have hb := b.is_lt
      omega
  | succ n ih =>
      rcases Fin.eq_castSucc_or_eq_last b with hPrefix | hLast
      · obtain ⟨b₀, hb₀⟩ := hPrefix
        subst b
        have haNotLast : a ≠ Fin.last (n + 1) := by
          intro ha
          subst a
          have hb₀lt := b₀.is_lt
          change n + 1 + 2 ≤ b₀.val at hfar
          omega
        obtain ⟨a₀, ha₀⟩ := Fin.eq_castSucc_of_ne_last haNotLast
        subst a
        change a₀.val + 2 ≤ b₀.val at hfar
        let bp : Fin (n + 1) := ⟨b₀.val - 1, by
          have hb₀lt := b₀.is_lt
          omega⟩
        have hPred :
            (⟨b₀.castSucc.val - 1, by
              have hb₀lt := b₀.is_lt
              omega⟩ : Fin (n + 2)) = bp.castSucc := by
          apply Fin.ext
          rfl
        rw [hPred]
        simp only [tensorPowInsert_castSucc]
        have hIH :
            (tensorPowInsert T f n a₀).comp
                (tensorPowInsert T f (n + 1) b₀)
                (show (1 : ℤ) + 1 = 2 by rfl) +
              (tensorPowInsert T f n bp).comp
                (tensorPowInsertPrefix T n
                  (tensorPowInsert T f n a₀))
                (show (1 : ℤ) + 1 = 2 by rfl) = 0 := by
          simpa only [bp, tensorPowInsert_castSucc] using
            ih (a := a₀) (b := b₀) hfar
        change
          (HomComplex.Cochain.tensorRightId
              (tensorPowInsert T f n a₀) T).comp
              (HomComplex.Cochain.tensorRightId
                (tensorPowInsert T f (n + 1) b₀) T)
              (show (1 : ℤ) + 1 = 2 by rfl) +
            (HomComplex.Cochain.tensorRightId
              (tensorPowInsert T f n bp) T).comp
              (HomComplex.Cochain.tensorRightId
                (tensorPowInsertPrefix T n
                  (tensorPowInsert T f n a₀)) T)
              (show (1 : ℤ) + 1 = 2 by rfl) = 0
        rw [HomComplex.Cochain.tensorRightId_comp,
          HomComplex.Cochain.tensorRightId_comp,
          ← HomComplex.Cochain.tensorRightId_add,
          hIH, HomComplex.Cochain.tensorRightId_zero]
      · subst b
        have haNotLast : a ≠ Fin.last (n + 1) := by
          intro ha
          subst a
          change n + 1 + 2 ≤ n + 2 at hfar
          omega
        obtain ⟨a₀, ha₀⟩ := Fin.eq_castSucc_of_ne_last haNotLast
        subst a
        have hPred :
            (⟨(Fin.last (n + 2)).val - 1, by
              simp only [Fin.val_last]
              omega⟩ : Fin (n + 2)) = Fin.last (n + 1) := by
          apply Fin.ext
          simp only [Fin.val_last]
          omega
        rw [hPred]
        simp only [tensorPowInsert_last, tensorPowInsert_castSucc]
        exact tensorPowInsertPrefix_last_disjoint T f n
          (tensorPowInsert T f n a₀)

section Overlap

-- The monoidal coherence (pentagon) used for overlap whiskering needs the
-- ambient tensor-unit and four-fold tensor hypotheses.  These are scoped to
-- this section so the disjoint-insertion API above is unchanged.
variable [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)]
variable [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).flip.obj X)]
variable [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]

/- Differential-compatibility (`δ`-cocycle) lemmas for recursive insertion:
last-slot, prefix, and general positions. Generic in `T f`; the binary
insertion cocycle hypothesis is the only input. -/
omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)]
  [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).flip.obj X)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] in
/-- Last-slot insertion is a cocycle when the binary insertion is, by
`δ_comp_ofHom` plus Leibniz `tensor_δ_v` with `δ_ofHom`. Generic in `T f`. -/
public theorem tensorPowInsertLast_δ
    (T : CochainComplex (ModuleCat R) ℤ)
    (f : HomComplex.Cochain T (HomologicalComplex.tensorObj T T) 1)
    (hf : HomComplex.δ 1 2 f = 0) (n : ℕ) :
    HomComplex.δ 1 2 (tensorPowInsertLast T f n) = 0 := by
  have hDeltaId : HomComplex.δ (0 : ℤ) (0 + 1)
      (HomComplex.Cochain.ofHom (𝟙 (tensorPowObj T n))) = 0 :=
    HomComplex.δ_ofHom _
  have hf11 : HomComplex.δ 1 (1 + 1) f = 0 := hf
  have hTensor : HomComplex.δ (0 + 1) ((0 + 1) + 1)
      (HomComplex.Cochain.tensor
        (HomComplex.Cochain.ofHom (𝟙 (tensorPowObj T n))) f) = 0 := by
    apply HomComplex.Cochain.ext
    intro r s hrs
    have hT := HomComplex.Cochain.tensor_δ_v
      (HomComplex.Cochain.ofHom (𝟙 (tensorPowObj T n))) f r s hrs
    rw [hT]
    simp only [HomComplex.Cochain.zero_v]
    have hL : (HomComplex.Cochain.tensor
        (HomComplex.δ 0 (0 + 1)
          (HomComplex.Cochain.ofHom (𝟙 (tensorPowObj T n)))) f).v
        r s (by omega) = 0 := by
      rw [HomComplex.Cochain.tensor_v]
      apply HomologicalComplex.mapBifunctor.hom_ext
      intro i1 i2 hii
      rw [HomologicalComplex.ι_mapBifunctorDesc]
      have h0 : (HomComplex.δ 0 (0 + 1)
          (HomComplex.Cochain.ofHom (𝟙 (tensorPowObj T n)))).v
          i1 (i1 + (0 + 1)) rfl = 0 := by
        rw [hDeltaId]
      simp only [h0, MonoidalPreadditive.zero_tensor,
        smul_zero, zero_comp, comp_zero]
    have hR : (HomComplex.Cochain.tensor
        (HomComplex.Cochain.ofHom (𝟙 (tensorPowObj T n)))
        (HomComplex.δ 1 (1 + 1) f)).v r s (by omega) = 0 := by
      rw [HomComplex.Cochain.tensor_v]
      apply HomologicalComplex.mapBifunctor.hom_ext
      intro i1 i2 hii
      rw [HomologicalComplex.ι_mapBifunctorDesc]
      have h0 : (HomComplex.δ 1 (1 + 1) f).v
          i2 (i2 + (1 + 1)) rfl = 0 := by
        rw [hf11]
      simp only [h0, MonoidalPreadditive.tensor_zero,
        smul_zero, zero_comp, comp_zero]
    have h0 : (0 : ℤ).negOnePow = 1 := by decide
    rw [h0, hL, hR]
    simp only [smul_zero, add_zero]
  have hComp : HomComplex.δ (0 + 1) ((0 + 1) + 1)
      ((HomComplex.Cochain.tensor
        (HomComplex.Cochain.ofHom (𝟙 (tensorPowObj T n))) f).comp
        (HomComplex.Cochain.ofHom
          (HomologicalComplex.associator (tensorPowObj T n) T T).inv)
        (add_zero (0 + 1))) = 0 := by
    rw [HomComplex.δ_comp_ofHom, hTensor, HomComplex.Cochain.zero_comp]
  unfold tensorPowInsertLast
  exact hComp

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)]
  [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).flip.obj X)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃] in
/-- Prefix insertion is a cocycle when the inner insertion is, by
`tensorRightId_one` plus Leibniz `tensor_δ_v` with `δ_ofHom`. Generic. -/
public theorem tensorPowInsertPrefix_δ
    (T : CochainComplex (ModuleCat R) ℤ) (n : ℕ)
    (g : HomComplex.Cochain (tensorPowObj T (n + 1))
      (tensorPowObj T (n + 2)) 1)
    (hg : HomComplex.δ 1 2 g = 0) :
    HomComplex.δ 1 2 (tensorPowInsertPrefix T n g) = 0 := by
  have hDeltaId : HomComplex.δ (0 : ℤ) (0 + 1)
      (HomComplex.Cochain.ofHom (𝟙 T)) = 0 :=
    HomComplex.δ_ofHom _
  have hg11 : HomComplex.δ 1 (1 + 1) g = 0 := hg
  have hTensor : HomComplex.δ (1 + 0) ((1 + 0) + 1)
      (HomComplex.Cochain.tensor g
        (HomComplex.Cochain.ofHom (𝟙 T))) = 0 := by
    apply HomComplex.Cochain.ext
    intro r s hrs
    have hT := HomComplex.Cochain.tensor_δ_v g
      (HomComplex.Cochain.ofHom (𝟙 T)) r s hrs
    rw [hT]
    simp only [HomComplex.Cochain.zero_v]
    have hL : (HomComplex.Cochain.tensor
        (HomComplex.δ 1 (1 + 1) g)
        (HomComplex.Cochain.ofHom (𝟙 T))).v r s (by omega) = 0 := by
      rw [HomComplex.Cochain.tensor_v]
      apply HomologicalComplex.mapBifunctor.hom_ext
      intro i1 i2 hii
      rw [HomologicalComplex.ι_mapBifunctorDesc]
      have h0 : (HomComplex.δ 1 (1 + 1) g).v
          i1 (i1 + (1 + 1)) rfl = 0 := by
        rw [hg11]
      simp only [h0, MonoidalPreadditive.zero_tensor,
        smul_zero, zero_comp, comp_zero]
    have hR : (HomComplex.Cochain.tensor g
        (HomComplex.δ 0 (0 + 1)
          (HomComplex.Cochain.ofHom (𝟙 T)))).v r s (by omega) = 0 := by
      rw [HomComplex.Cochain.tensor_v]
      apply HomologicalComplex.mapBifunctor.hom_ext
      intro i1 i2 hii
      rw [HomologicalComplex.ι_mapBifunctorDesc]
      have h0 : (HomComplex.δ 0 (0 + 1)
          (HomComplex.Cochain.ofHom (𝟙 T))).v
          i2 (i2 + (0 + 1)) rfl = 0 := by
        rw [hDeltaId]
      simp only [h0, MonoidalPreadditive.tensor_zero,
        smul_zero, zero_comp, comp_zero]
    have h1 : (1 : ℤ).negOnePow = -1 := by decide
    rw [h1, hL, hR]
    simp only [smul_zero, add_zero]
  rw [tensorPowInsertPrefix_eq_tensorRightId,
    HomComplex.Cochain.tensorRightId_one]
  exact hTensor

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)]
  [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).flip.obj X)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] in
/-- Every recursive insertion is a cocycle when the binary insertion is, by
induction on `n` splitting last-slot and prefix positions. Generic. -/
public theorem tensorPowInsert_δ
    (T : CochainComplex (ModuleCat R) ℤ)
    (f : HomComplex.Cochain T (HomologicalComplex.tensorObj T T) 1)
    (hf : HomComplex.δ 1 2 f = 0) (n : ℕ) (k : Fin (n + 1)) :
    HomComplex.δ 1 2 (tensorPowInsert T f n k) = 0 := by
  induction n with
  | zero =>
      have h0 : tensorPowInsert T f 0 k = tensorPowInsertLast T f 0 := rfl
      rw [h0]
      exact tensorPowInsertLast_δ T f hf 0
  | succ n ih =>
      rw [tensorPowInsert]
      split
      · exact tensorPowInsertLast_δ T f hf (n + 1)
      · rename_i hk
        exact tensorPowInsertPrefix_δ T n _ (ih _)

set_option maxHeartbeats 800000 in
-- Rewriting with `tensor_assoc`/`tensor_comp_tensor` over large whiskered
-- composites exceeds the default budget.
/-- Overlap cancellation for last-slot insertions, whiskered from a binary
anti-coassociativity law.  The first composite expands the left output of the
first insertion (via the prefix route) and the second expands the right
output (via the last route); both are transported to the common
right-associated endpoint where the binary law applies. -/
private theorem tensor_degree_one_overlap_cancel
    (P T : CochainComplex (ModuleCat R) ℤ)
    (f : HomComplex.Cochain T (HomologicalComplex.tensorObj T T) 1)
    (hCoassoc : ((f.comp (HomComplex.Cochain.tensor f (HomComplex.Cochain.ofHom (𝟙 T)))
        (by omega : (1 : ℤ) + (1 + 0) = 2)).comp
        (HomComplex.Cochain.ofHom (HomologicalComplex.associator T T T).hom)
        (add_zero 2)) +
        f.comp (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 T)) f)
          (by omega : (1 : ℤ) + (0 + 1) = 2) = 0) :
    (((HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f).comp
          (HomComplex.Cochain.ofHom (HomologicalComplex.associator P T T).inv)
          (show (0 + 1) + 0 = 1 by omega)).comp
        (HomComplex.Cochain.tensor
          ((HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f).comp
            (HomComplex.Cochain.ofHom (HomologicalComplex.associator P T T).inv)
            (show (0 + 1) + 0 = 1 by omega))
          (HomComplex.Cochain.ofHom (𝟙 T)))
        (show (1 : ℤ) + 1 = 2 by rfl) +
      (((HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f).comp
          (HomComplex.Cochain.ofHom (HomologicalComplex.associator P T T).inv)
          (show (0 + 1) + 0 = 1 by omega)).comp
        ((HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom
              (𝟙 (HomologicalComplex.tensorObj P T))) f).comp
          (HomComplex.Cochain.ofHom (HomologicalComplex.associator
              (HomologicalComplex.tensorObj P T) T T).inv)
          (show (0 + 1) + 0 = 1 by omega)))
        (show (1 : ℤ) + 1 = 2 by rfl)) = 0 := by
  -- The prefix route is the tensor of the two last-insertion halves.
  have hPrefixExpand :
      (HomComplex.Cochain.tensor
          (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f)
          (HomComplex.Cochain.ofHom (𝟙 T))).comp
        (HomComplex.Cochain.tensor
          (HomComplex.Cochain.ofHom (HomologicalComplex.associator P T T).inv)
          (HomComplex.Cochain.ofHom (𝟙 T)))
        (show ((0 + 1) + 0) + (0 + 0) = 1 + 0 by omega) =
      HomComplex.Cochain.tensor
        ((HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f).comp
          (HomComplex.Cochain.ofHom (HomologicalComplex.associator P T T).inv)
          (show (0 + 1) + 0 = 1 by omega))
        (HomComplex.Cochain.ofHom (𝟙 T)) := by
    have h0 := HomComplex.Cochain.tensor_comp_tensor
      (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f)
      (HomComplex.Cochain.ofHom (HomologicalComplex.associator P T T).inv)
      (HomComplex.Cochain.ofHom (𝟙 T)) (HomComplex.Cochain.ofHom (𝟙 T))
    simp only [zero_mul, Int.negOnePow_zero, one_smul,
      ← HomComplex.Cochain.ofHom_comp, Category.id_comp] at h0
    exact h0
  -- Moving the inverse associator past the left-expanded tensor.
  have hTA := HomComplex.Cochain.tensor_assoc
    (HomComplex.Cochain.ofHom (𝟙 P)) f (HomComplex.Cochain.ofHom (𝟙 T))
  have hMoveA :
      (HomComplex.Cochain.ofHom (HomologicalComplex.associator P T T).inv).comp
        (HomComplex.Cochain.tensor
          (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f)
          (HomComplex.Cochain.ofHom (𝟙 T)))
        (zero_add ((0 + 1) + 0)) =
      (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P))
        (HomComplex.Cochain.tensor f (HomComplex.Cochain.ofHom (𝟙 T)))).comp
        (HomComplex.Cochain.ofHom (HomologicalComplex.associator P
          (HomologicalComplex.tensorObj T T) T).inv)
        (add_zero (0 + (1 + 0))) := by
    have hX :
        (HomComplex.Cochain.tensor
            (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f)
            (HomComplex.Cochain.ofHom (𝟙 T))) =
          ((HomComplex.Cochain.ofHom
              (HomologicalComplex.associator P T T).hom).comp
            (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P))
              (HomComplex.Cochain.tensor f (HomComplex.Cochain.ofHom (𝟙 T))))
            (zero_add (0 + (1 + 0)))).comp
          (HomComplex.Cochain.ofHom (HomologicalComplex.associator P
            (HomologicalComplex.tensorObj T T) T).inv)
          (add_zero (0 + (1 + 0))) := by
      rw [← hTA]
      rw [HomComplex.Cochain.comp_assoc_of_second_is_zero_cochain]
      rw [← HomComplex.Cochain.ofHom_comp, Iso.hom_inv_id,
        HomComplex.Cochain.comp_id]
    rw [hX]
    rw [HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain]
    rw [← HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain]
    rw [← HomComplex.Cochain.ofHom_comp, Iso.inv_hom_id,
      HomComplex.Cochain.id_comp]
  -- Merging the two left-whiskered halves of the prefix route.
  have hMergeA :
      (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f).comp
        (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P))
          (HomComplex.Cochain.tensor f (HomComplex.Cochain.ofHom (𝟙 T))))
        (show (0 + 1) + (0 + (1 + 0)) = 0 + 2 by omega) =
      HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P))
        (f.comp (HomComplex.Cochain.tensor f (HomComplex.Cochain.ofHom (𝟙 T)))
          (by omega : (1 : ℤ) + (1 + 0) = 2)) := by
    have h0 := HomComplex.Cochain.tensor_comp_tensor
      (HomComplex.Cochain.ofHom (𝟙 P)) (HomComplex.Cochain.ofHom (𝟙 P)) f
      (HomComplex.Cochain.tensor f (HomComplex.Cochain.ofHom (𝟙 T)))
    simp only [mul_zero, Int.negOnePow_zero, one_smul,
      ← HomComplex.Cochain.ofHom_comp, Category.id_comp] at h0
    exact h0
  -- The trailing reassociation of the prefix route as a single zero cochain.
  have hOfHomA :
      (HomComplex.Cochain.ofHom (HomologicalComplex.associator P
        (HomologicalComplex.tensorObj T T) T).inv).comp
        (HomComplex.Cochain.tensor
          (HomComplex.Cochain.ofHom (HomologicalComplex.associator P T T).inv)
          (HomComplex.Cochain.ofHom (𝟙 T)))
        (show 0 + (0 + 0) = 0 by omega) =
      HomComplex.Cochain.ofHom
        ((HomologicalComplex.associator P (HomologicalComplex.tensorObj T T) T).inv ≫
          HomologicalComplex.tensorHom (HomologicalComplex.associator P T T).inv
            (𝟙 T)) := by
    rw [HomComplex.Cochain.tensor_ofHom, ← HomComplex.Cochain.ofHom_comp]
  -- The prefix-route composite, whiskered over the left binary route.
  have hTermAPre :
      (((HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f).comp
            (HomComplex.Cochain.ofHom (HomologicalComplex.associator P T T).inv)
            (show (0 + 1) + 0 = 1 by omega)).comp
          (HomComplex.Cochain.tensor
            ((HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f).comp
              (HomComplex.Cochain.ofHom (HomologicalComplex.associator P T T).inv)
              (show (0 + 1) + 0 = 1 by omega))
            (HomComplex.Cochain.ofHom (𝟙 T)))
          (show (1 : ℤ) + 1 = 2 by rfl)) =
      (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P))
          (f.comp (HomComplex.Cochain.tensor f (HomComplex.Cochain.ofHom (𝟙 T)))
            (by omega : (1 : ℤ) + (1 + 0) = 2))).comp
        (HomComplex.Cochain.ofHom
          ((HomologicalComplex.associator P (HomologicalComplex.tensorObj T T) T).inv ≫
            HomologicalComplex.tensorHom (HomologicalComplex.associator P T T).inv
              (𝟙 T)))
        (show (0 + 2) + 0 = 2 by omega) := by
    rw [← hPrefixExpand]
    rw [HomComplex.Cochain.comp_assoc_of_second_is_zero_cochain]
    rw [← HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain]
    rw [hMoveA]
    rw [HomComplex.Cochain.comp_assoc_of_second_is_zero_cochain]
    rw [hOfHomA]
    rw [← HomComplex.Cochain.comp_assoc_of_third_is_zero_cochain]
    rw [hMergeA]
  have hIdPT :
      HomComplex.Cochain.ofHom (𝟙 (HomologicalComplex.tensorObj P T)) =
      HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P))
        (HomComplex.Cochain.ofHom (𝟙 T)) :=
    (HomComplex.Cochain.tensor_ofHom_id_id P T).symm
  -- Moving the inverse associator past the right-expanded tensor.
  have hTB := HomComplex.Cochain.tensor_assoc
    (HomComplex.Cochain.ofHom (𝟙 P)) (HomComplex.Cochain.ofHom (𝟙 T)) f
  have hMoveB :
      (HomComplex.Cochain.ofHom (HomologicalComplex.associator P T T).inv).comp
        (HomComplex.Cochain.tensor
          (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P))
            (HomComplex.Cochain.ofHom (𝟙 T)))
          f)
        (zero_add ((0 + 0) + 1)) =
      (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P))
        (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 T)) f)).comp
        (HomComplex.Cochain.ofHom (HomologicalComplex.associator P T
          (HomologicalComplex.tensorObj T T)).inv)
        (add_zero (0 + (0 + 1))) := by
    have hX2 :
        (HomComplex.Cochain.tensor
            (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P))
              (HomComplex.Cochain.ofHom (𝟙 T)))
            f) =
          ((HomComplex.Cochain.ofHom
              (HomologicalComplex.associator P T T).hom).comp
            (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P))
              (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 T)) f))
            (zero_add (0 + (0 + 1)))).comp
          (HomComplex.Cochain.ofHom (HomologicalComplex.associator P T
            (HomologicalComplex.tensorObj T T)).inv)
          (add_zero (0 + (0 + 1))) := by
      rw [← hTB]
      rw [HomComplex.Cochain.comp_assoc_of_second_is_zero_cochain]
      rw [← HomComplex.Cochain.ofHom_comp, Iso.hom_inv_id,
        HomComplex.Cochain.comp_id]
    rw [hX2]
    rw [HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain]
    rw [← HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain]
    rw [← HomComplex.Cochain.ofHom_comp, Iso.inv_hom_id,
      HomComplex.Cochain.id_comp]
  -- Merging the two left-whiskered halves of the last route.
  have hMergeB :
      (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f).comp
        (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P))
          (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 T)) f))
        (show (0 + 1) + (0 + (0 + 1)) = 0 + 2 by omega) =
      HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P))
        (f.comp (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 T)) f)
          (by omega : (1 : ℤ) + (0 + 1) = 2)) := by
    have h0 := HomComplex.Cochain.tensor_comp_tensor
      (HomComplex.Cochain.ofHom (𝟙 P)) (HomComplex.Cochain.ofHom (𝟙 P)) f
      (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 T)) f)
    simp only [mul_zero, Int.negOnePow_zero, one_smul,
      ← HomComplex.Cochain.ofHom_comp, Category.id_comp] at h0
    exact h0
  -- The trailing reassociation of the last route as a single zero cochain.
  have hOfHomB :
      (HomComplex.Cochain.ofHom (HomologicalComplex.associator P T
        (HomologicalComplex.tensorObj T T)).inv).comp
        (HomComplex.Cochain.ofHom (HomologicalComplex.associator
          (HomologicalComplex.tensorObj P T) T T).inv)
        (zero_add 0) =
      HomComplex.Cochain.ofHom
        ((HomologicalComplex.associator P T (HomologicalComplex.tensorObj T T)).inv ≫
          (HomologicalComplex.associator (HomologicalComplex.tensorObj P T) T T).inv) := by
    rw [← HomComplex.Cochain.ofHom_comp]
  -- The last-route composite, whiskered over the right binary route.
  have hTermBPre :
      (((HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f).comp
            (HomComplex.Cochain.ofHom (HomologicalComplex.associator P T T).inv)
            (show (0 + 1) + 0 = 1 by omega)).comp
          ((HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom
              (𝟙 (HomologicalComplex.tensorObj P T))) f).comp
            (HomComplex.Cochain.ofHom (HomologicalComplex.associator
                (HomologicalComplex.tensorObj P T) T T).inv)
            (show (0 + 1) + 0 = 1 by omega))
          (show (1 : ℤ) + 1 = 2 by rfl)) =
      (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P))
          (f.comp
            (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 T)) f)
            (by omega : (1 : ℤ) + (0 + 1) = 2))).comp
        (HomComplex.Cochain.ofHom
          ((HomologicalComplex.associator P T (HomologicalComplex.tensorObj T T)).inv ≫
            (HomologicalComplex.associator (HomologicalComplex.tensorObj P T) T T).inv))
        (show (0 + 2) + 0 = 2 by omega) := by
    rw [hIdPT]
    rw [HomComplex.Cochain.comp_assoc_of_second_is_zero_cochain]
    rw [← HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain]
    rw [hMoveB]
    rw [HomComplex.Cochain.comp_assoc_of_second_is_zero_cochain]
    rw [hOfHomB]
    rw [← HomComplex.Cochain.comp_assoc_of_third_is_zero_cochain]
    rw [hMergeB]
  -- Pentagon coherence: the two reassociations differ by the binary associator.
  have hStar :
      ((HomologicalComplex.associator P (HomologicalComplex.tensorObj T T) T).inv ≫
        HomologicalComplex.tensorHom (HomologicalComplex.associator P T T).inv
          (𝟙 T)) =
      HomologicalComplex.tensorHom (𝟙 P)
          (HomologicalComplex.associator T T T).hom ≫
        ((HomologicalComplex.associator P T (HomologicalComplex.tensorObj T T)).inv ≫
          (HomologicalComplex.associator (HomologicalComplex.tensorObj P T) T T).inv) :=
    (MonoidalCategory.pentagon_hom_inv_inv_inv_inv (W := P) (X := T) (Y := T)
      (Z := T)).symm
  -- Absorbing the binary associator into the whiskered left route.
  have hMergeL :
      (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P))
          (f.comp (HomComplex.Cochain.tensor f (HomComplex.Cochain.ofHom (𝟙 T)))
            (by omega : (1 : ℤ) + (1 + 0) = 2))).comp
        (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P))
          (HomComplex.Cochain.ofHom (HomologicalComplex.associator T T T).hom))
        (show (0 + 2) + (0 + 0) = 0 + 2 by omega) =
      HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P))
        (((f.comp (HomComplex.Cochain.tensor f (HomComplex.Cochain.ofHom (𝟙 T)))
            (by omega : (1 : ℤ) + (1 + 0) = 2)).comp
          (HomComplex.Cochain.ofHom (HomologicalComplex.associator T T T).hom)
          (add_zero 2))) := by
    have h0 := HomComplex.Cochain.tensor_comp_tensor
      (HomComplex.Cochain.ofHom (𝟙 P)) (HomComplex.Cochain.ofHom (𝟙 P))
      (f.comp (HomComplex.Cochain.tensor f (HomComplex.Cochain.ofHom (𝟙 T)))
        (by omega : (1 : ℤ) + (1 + 0) = 2))
      (HomComplex.Cochain.ofHom (HomologicalComplex.associator T T T).hom)
    simp only [mul_zero, Int.negOnePow_zero, one_smul,
      ← HomComplex.Cochain.ofHom_comp, Category.id_comp] at h0
    exact h0
  -- The prefix-route composite over the full left binary route.
  have hTermA :
      (((HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f).comp
            (HomComplex.Cochain.ofHom (HomologicalComplex.associator P T T).inv)
            (show (0 + 1) + 0 = 1 by omega)).comp
          (HomComplex.Cochain.tensor
            ((HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f).comp
              (HomComplex.Cochain.ofHom (HomologicalComplex.associator P T T).inv)
              (show (0 + 1) + 0 = 1 by omega))
            (HomComplex.Cochain.ofHom (𝟙 T)))
          (show (1 : ℤ) + 1 = 2 by rfl)) =
      (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P))
          ((f.comp (HomComplex.Cochain.tensor f (HomComplex.Cochain.ofHom (𝟙 T)))
              (by omega : (1 : ℤ) + (1 + 0) = 2)).comp
            (HomComplex.Cochain.ofHom (HomologicalComplex.associator T T T).hom)
            (add_zero 2))).comp
        (HomComplex.Cochain.ofHom
          ((HomologicalComplex.associator P T (HomologicalComplex.tensorObj T T)).inv ≫
            (HomologicalComplex.associator (HomologicalComplex.tensorObj P T) T T).inv))
        (show (0 + 2) + 0 = 2 by omega) := by
    rw [hTermAPre, hStar, HomComplex.Cochain.ofHom_comp,
      ← HomComplex.Cochain.tensor_ofHom]
    rw [← HomComplex.Cochain.comp_assoc_of_third_is_zero_cochain]
    rw [hMergeL]
  rw [hTermA, hTermBPre, ← HomComplex.Cochain.add_comp,
    ← HomComplex.Cochain.tensor_add_right, hCoassoc,
    HomComplex.Cochain.tensor_zero_right, HomComplex.Cochain.zero_comp]

set_option maxHeartbeats 800000 in
-- Normalizing the tensor-power endpoint transports exceeds the default budget.
/-- Last-slot overlap cancellation for recursive tensor-power insertions. -/
private theorem tensorPowInsertLast_overlap
    (T : CochainComplex (ModuleCat R) ℤ)
    (f : HomComplex.Cochain T (HomologicalComplex.tensorObj T T) 1)
    (hCoassoc : ((f.comp (HomComplex.Cochain.tensor f (HomComplex.Cochain.ofHom (𝟙 T)))
        (by omega : (1 : ℤ) + (1 + 0) = 2)).comp
        (HomComplex.Cochain.ofHom (HomologicalComplex.associator T T T).hom)
        (add_zero 2)) +
        f.comp (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 T)) f)
          (by omega : (1 : ℤ) + (0 + 1) = 2) = 0)
    (n : ℕ) :
    (tensorPowInsertLast T f n).comp
        (tensorPowInsertPrefix T n (tensorPowInsertLast T f n))
        (show (1 : ℤ) + 1 = 2 by rfl) +
      (tensorPowInsertLast T f n).comp
        (tensorPowInsertLast T f (n + 1))
        (show (1 : ℤ) + 1 = 2 by rfl) = 0 := by
  simp only [tensorPowInsertLast, tensorPowObj_succ]
  exact tensor_degree_one_overlap_cancel (tensorPowObj T n) T f hCoassoc

/-- Overlap cancellation for recursive tensor-power insertions: inserting at
`t` and then at `t` or `t + 1` in the expanded word gives cancelling pairs,
whenever the binary cochain is anti-coassociative. -/
theorem tensorPowInsert_overlap_of_antiCoassoc
    (T : CochainComplex (ModuleCat R) ℤ)
    (f : HomComplex.Cochain T (HomologicalComplex.tensorObj T T) 1)
    (hCoassoc : ((f.comp (HomComplex.Cochain.tensor f (HomComplex.Cochain.ofHom (𝟙 T)))
        (by omega : (1 : ℤ) + (1 + 0) = 2)).comp
        (HomComplex.Cochain.ofHom (HomologicalComplex.associator T T T).hom)
        (add_zero 2)) +
        f.comp (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 T)) f)
          (by omega : (1 : ℤ) + (0 + 1) = 2) = 0)
    (n : ℕ) (t : Fin (n + 1)) :
    (tensorPowInsert T f n t).comp
        (tensorPowInsert T f (n + 1) ⟨t.val, by have ht := t.is_lt; omega⟩)
        (show (1 : ℤ) + 1 = 2 by rfl) +
      (tensorPowInsert T f n t).comp
        (tensorPowInsert T f (n + 1) ⟨t.val + 1, by have ht := t.is_lt; omega⟩)
        (show (1 : ℤ) + 1 = 2 by rfl) = 0 := by
  induction n with
  | zero =>
      have ht : t = Fin.last 0 := by
        apply Fin.ext
        have hlt := t.is_lt
        simp only [Fin.val_last]
        omega
      subst ht
      have h0 : (⟨(Fin.last 0).val, by have ht := (Fin.last 0).is_lt; omega⟩ :
          Fin (0 + 1 + 1)) = (Fin.last 0).castSucc :=
        Fin.ext rfl
      have h1 : (⟨(Fin.last 0).val + 1, by have ht := (Fin.last 0).is_lt; omega⟩ :
          Fin (0 + 1 + 1)) = Fin.last 1 :=
        Fin.ext (by decide)
      rw [h0, h1]
      simp only [tensorPowInsert_last, tensorPowInsert_castSucc]
      exact tensorPowInsertLast_overlap T f hCoassoc 0
  | succ n ih =>
      rcases Fin.eq_castSucc_or_eq_last t with ⟨k, rfl⟩ | rfl
      · have hIdx0 : (⟨k.castSucc.val, by have hk := k.castSucc.is_lt; omega⟩ :
            Fin (n + 1 + 1 + 1)) =
            (⟨k.val, by have hk := k.is_lt; omega⟩ : Fin (n + 1 + 1)).castSucc :=
          Fin.ext rfl
        have hIdx1 : (⟨k.castSucc.val + 1, by have hk := k.castSucc.is_lt; omega⟩ :
            Fin (n + 1 + 1 + 1)) =
            (⟨k.val + 1, by have hk := k.is_lt; omega⟩ : Fin (n + 1 + 1)).castSucc :=
          Fin.ext rfl
        rw [hIdx0, hIdx1]
        simp only [tensorPowInsert_castSucc]
        have hIH :
            (tensorPowInsert T f n k).comp
                (tensorPowInsert T f (n + 1)
                  ⟨k.val, by have hk := k.is_lt; omega⟩)
                (show (1 : ℤ) + 1 = 2 by rfl) +
              (tensorPowInsert T f n k).comp
                (tensorPowInsert T f (n + 1)
                  ⟨k.val + 1, by have hk := k.is_lt; omega⟩)
                (show (1 : ℤ) + 1 = 2 by rfl) = 0 :=
          ih k
        change
          (HomComplex.Cochain.tensorRightId
              (tensorPowInsert T f n k) T).comp
            (HomComplex.Cochain.tensorRightId
              (tensorPowInsert T f (n + 1)
                ⟨k.val, by have hk := k.is_lt; omega⟩) T)
            (show (1 : ℤ) + 1 = 2 by rfl) +
          (HomComplex.Cochain.tensorRightId
              (tensorPowInsert T f n k) T).comp
            (HomComplex.Cochain.tensorRightId
              (tensorPowInsert T f (n + 1)
                ⟨k.val + 1, by have hk := k.is_lt; omega⟩) T)
            (show (1 : ℤ) + 1 = 2 by rfl) = 0
        rw [HomComplex.Cochain.tensorRightId_comp,
          HomComplex.Cochain.tensorRightId_comp,
          ← HomComplex.Cochain.tensorRightId_add, hIH,
          HomComplex.Cochain.tensorRightId_zero]
      · have hJ0 : (⟨(Fin.last (n + 1)).val,
            by have ht := (Fin.last (n + 1)).is_lt; omega⟩ :
            Fin (n + 1 + 1 + 1)) = (Fin.last (n + 1)).castSucc :=
          Fin.ext rfl
        have hJ1 : (⟨(Fin.last (n + 1)).val + 1,
            by have ht := (Fin.last (n + 1)).is_lt; omega⟩ :
            Fin (n + 1 + 1 + 1)) = Fin.last (n + 1 + 1) := by
          apply Fin.ext
          simp only [Fin.val_last]
        rw [hJ0, hJ1]
        simp only [tensorPowInsert_last, tensorPowInsert_castSucc]
        exact tensorPowInsertLast_overlap T f hCoassoc (n + 1)

end Overlap

end CochainComplex
