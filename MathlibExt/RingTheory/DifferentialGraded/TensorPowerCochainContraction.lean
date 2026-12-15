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
# Degree-one contractions in tensor powers

A homogeneous degree-one cochain from `T ⊗ T` to `T` contracts adjacent factors
in each finite left-associated tensor power. Earlier slots are obtained by
tensoring the contraction with the degree-zero identity on the final factor.

Two disjoint contractions cancel with their Koszul signs and index shift.
Antiassociativity gives the adjacent-slot cancellation. The internal Hom
differential of each contraction is computed from that of the binary cochain.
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


/-- Contract a degree-one cochain in the final slot of a left-associated tensor
power. -/
noncomputable def tensorPowContractLast
    (T : CochainComplex (ModuleCat R) ℤ)
    (f : HomComplex.Cochain (HomologicalComplex.tensorObj T T) T 1)
    (n : ℕ) :
    HomComplex.Cochain (tensorPowObj T (n + 2)) (tensorPowObj T (n + 1)) 1 :=
  (HomComplex.Cochain.ofHom
      (HomologicalComplex.associator (tensorPowObj T n) T T).hom).comp
    (HomComplex.Cochain.tensor
      (HomComplex.Cochain.ofHom (𝟙 (tensorPowObj T n))) f)
    (by omega)

/-- Extend a degree-one map between consecutive tensor powers across one
unchanged final factor. -/
noncomputable def tensorPowContractPrefix
    (T : CochainComplex (ModuleCat R) ℤ) (n : ℕ)
    (g : HomComplex.Cochain (tensorPowObj T (n + 2))
      (tensorPowObj T (n + 1)) 1) :
    HomComplex.Cochain (tensorPowObj T (n + 3))
      (tensorPowObj T (n + 2)) 1 := by
  change HomComplex.Cochain
    (HomologicalComplex.tensorObj (tensorPowObj T (n + 2)) T)
    (HomologicalComplex.tensorObj (tensorPowObj T (n + 1)) T) 1
  exact HomComplex.Cochain.tensorRightId g T

omit [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
    GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃] in
/-- Extending a contraction across a final factor is the generic
degree-preserving right-identity tensor operation. -/
@[simp]
theorem tensorPowContractPrefix_eq_tensorRightId
    (T : CochainComplex (ModuleCat R) ℤ) (n : ℕ)
    (g : HomComplex.Cochain (tensorPowObj T (n + 2))
      (tensorPowObj T (n + 1)) 1) :
    tensorPowContractPrefix T n g =
      HomComplex.Cochain.tensorRightId g T := by
  rfl

/-- Two degree-one cochains acting in a prefix and a newly appended tensor
factor cancel after reversing their order. -/
private theorem tensor_degree_one_last_disjoint_contract_cancel
    {P Q T : CochainComplex (ModuleCat R) ℤ}
    (a : HomComplex.Cochain Q P 1)
    (f : HomComplex.Cochain (HomologicalComplex.tensorObj T T) T 1) :
    ((HomComplex.Cochain.ofHom
          (HomologicalComplex.associator Q T T).hom).comp
        (HomComplex.Cochain.tensor
          (HomComplex.Cochain.ofHom (𝟙 Q)) f)
        (zero_add 1)).comp
      (HomComplex.Cochain.tensor a
        (HomComplex.Cochain.ofHom (𝟙 T)))
      (show (1 : ℤ) + 1 = 2 by rfl) +
    (HomComplex.Cochain.tensor
        (HomComplex.Cochain.tensor a
          (HomComplex.Cochain.ofHom (𝟙 T)))
        (HomComplex.Cochain.ofHom (𝟙 T))).comp
      ((HomComplex.Cochain.ofHom
          (HomologicalComplex.associator P T T).hom).comp
        (HomComplex.Cochain.tensor
          (HomComplex.Cochain.ofHom (𝟙 P)) f)
        (zero_add 1))
      (show (1 : ℤ) + 1 = 2 by rfl) = 0 := by
  have hFirst :
      ((HomComplex.Cochain.ofHom
            (HomologicalComplex.associator Q T T).hom).comp
          (HomComplex.Cochain.tensor
            (HomComplex.Cochain.ofHom (𝟙 Q)) f)
          (zero_add 1)).comp
        (HomComplex.Cochain.tensor a
          (HomComplex.Cochain.ofHom (𝟙 T)))
        (show (1 : ℤ) + 1 = 2 by rfl) =
      (HomComplex.Cochain.ofHom
          (HomologicalComplex.associator Q T T).hom).comp
        (HomComplex.Cochain.tensor a f)
        (zero_add 2) := by
    rw [HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain]
    rw [HomComplex.Cochain.tensor_comp_tensor]
    simp only [zero_mul, Int.negOnePow_zero, one_smul,
      HomComplex.Cochain.id_comp, HomComplex.Cochain.comp_id]
  have hAssoc := HomComplex.Cochain.tensor_assoc a
    (HomComplex.Cochain.ofHom (𝟙 T)) (HomComplex.Cochain.ofHom (𝟙 T))
  have hSecond :
      (HomComplex.Cochain.tensor
          (HomComplex.Cochain.tensor a
            (HomComplex.Cochain.ofHom (𝟙 T)))
          (HomComplex.Cochain.ofHom (𝟙 T))).comp
        ((HomComplex.Cochain.ofHom
            (HomologicalComplex.associator P T T).hom).comp
          (HomComplex.Cochain.tensor
            (HomComplex.Cochain.ofHom (𝟙 P)) f)
          (zero_add 1))
        (show (1 : ℤ) + 1 = 2 by rfl) =
      -((HomComplex.Cochain.ofHom
          (HomologicalComplex.associator Q T T).hom).comp
        (HomComplex.Cochain.tensor a f)
        (zero_add 2)) := by
    rw [← HomComplex.Cochain.comp_assoc_of_second_is_zero_cochain]
    rw [hAssoc]
    rw [HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain]
    rw [HomComplex.Cochain.tensor_comp_tensor]
    rw [HomComplex.Cochain.tensor_ofHom_id_id T T]
    simp only [one_mul, Int.negOnePow_one, Units.neg_smul, one_smul,
      HomComplex.Cochain.comp_id, HomComplex.Cochain.id_comp,
      HomComplex.Cochain.comp_neg]
  rw [hFirst, hSecond, add_neg_cancel]

/-- Contract a degree-one cochain at a specified slot of a finite tensor power.
Slots are numbered from the left. -/
noncomputable def tensorPowContract
    (T : CochainComplex (ModuleCat R) ℤ)
    (f : HomComplex.Cochain (HomologicalComplex.tensorObj T T) T 1) :
    ∀ (n : ℕ), Fin (n + 1) →
      HomComplex.Cochain (tensorPowObj T (n + 2)) (tensorPowObj T (n + 1)) 1
  | 0, _ => tensorPowContractLast T f 0
  | n + 1, k =>
      if h : k.val = n + 1 then
        tensorPowContractLast T f (n + 1)
      else
        tensorPowContractPrefix T n (tensorPowContract T f n ⟨k.val, by omega⟩)

/-- Contraction at the final slot is the explicit last-slot contraction. -/
@[simp]
theorem tensorPowContract_last
    (T : CochainComplex (ModuleCat R) ℤ)
    (f : HomComplex.Cochain (HomologicalComplex.tensorObj T T) T 1)
    (n : ℕ) :
    tensorPowContract T f n (Fin.last n) = tensorPowContractLast T f n := by
  cases n with
  | zero => rfl
  | succ n =>
      rw [tensorPowContract]
      split
      · rfl
      · rename_i h
        exact False.elim (h rfl)

/-- A contraction strictly before the final slot is the corresponding prefix
contraction tensored with the degree-zero identity on the last factor. -/
@[simp]
theorem tensorPowContract_castSucc
    (T : CochainComplex (ModuleCat R) ℤ)
    (f : HomComplex.Cochain (HomologicalComplex.tensorObj T T) T 1)
    (n : ℕ) (k : Fin (n + 1)) :
    tensorPowContract T f (n + 1) k.castSucc =
      tensorPowContractPrefix T n (tensorPowContract T f n k) := by
  have hklt := k.is_lt
  rw [tensorPowContract]
  split
  · rename_i h
    change k.val = n + 1 at h
    omega
  · rename_i h
    have hfin : (⟨k.castSucc.val, by omega⟩ : Fin (n + 1)) = k := Fin.ext rfl
    rw [hfin]

/-- The recursive prefix extension satisfies the generic last-slot disjoint
cancellation in consecutive tensor powers. -/
theorem tensorPowContractPrefix_last_disjoint
    (T : CochainComplex (ModuleCat R) ℤ)
    (f : HomComplex.Cochain (HomologicalComplex.tensorObj T T) T 1)
    (n : ℕ)
    (g : HomComplex.Cochain (tensorPowObj T (n + 2))
      (tensorPowObj T (n + 1)) 1) :
    (tensorPowContractLast T f (n + 2)).comp
        (tensorPowContractPrefix T n g)
        (show (1 : ℤ) + 1 = 2 by rfl) +
      (tensorPowContractPrefix T (n + 1)
        (tensorPowContractPrefix T n g)).comp
        (tensorPowContractLast T f (n + 1))
        (show (1 : ℤ) + 1 = 2 by rfl) = 0 := by
  have hLastFar : tensorPowContractLast T f (n + 2) =
      (HomComplex.Cochain.ofHom
          (HomologicalComplex.associator (tensorPowObj T (n + 2)) T T).hom).comp
        (HomComplex.Cochain.tensor
          (HomComplex.Cochain.ofHom (𝟙 (tensorPowObj T (n + 2)))) f)
        (zero_add 1) := rfl
  have hLastNear : tensorPowContractLast T f (n + 1) =
      (HomComplex.Cochain.ofHom
          (HomologicalComplex.associator (tensorPowObj T (n + 1)) T T).hom).comp
        (HomComplex.Cochain.tensor
          (HomComplex.Cochain.ofHom (𝟙 (tensorPowObj T (n + 1)))) f)
        (zero_add 1) := rfl
  have hOuter : tensorPowContractPrefix T (n + 1)
        (tensorPowContractPrefix T n g) =
      HomComplex.Cochain.tensorRightId
        (tensorPowContractPrefix T n g) T :=
    tensorPowContractPrefix_eq_tensorRightId T (n + 1) _
  rw [hLastFar, hLastNear, hOuter]
  simp only [tensorPowContractPrefix_eq_tensorRightId,
    HomComplex.Cochain.tensorRightId_one]
  exact tensor_degree_one_last_disjoint_contract_cancel g f

/-- Two degree-one contractions in tensor slots separated by at least one
factor cancel after reversing their order and shifting the later index. -/
theorem tensorPowContract_upperDisjoint
    (T : CochainComplex (ModuleCat R) ℤ)
    (f : HomComplex.Cochain (HomologicalComplex.tensorObj T T) T 1)
    (n : ℕ) (a : Fin (n + 1)) (b : Fin (n + 2))
    (hfar : a.val + 2 ≤ b.val) :
    (tensorPowContract T f (n + 1) b).comp
        (tensorPowContract T f n a)
        (show (1 : ℤ) + 1 = 2 by rfl) +
      (tensorPowContract T f (n + 1) ⟨a.val, by
        have _ha := a.is_lt
        omega⟩).comp
        (tensorPowContract T f n ⟨b.val - 1, by
          have _ha := a.is_lt
          have _hb := b.is_lt
          omega⟩)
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
        have hCastBridge :
            (⟨a₀.castSucc.val, by
              have ha₀lt := a₀.is_lt
              omega⟩ : Fin (n + 3)) = a₀.castSucc.castSucc := Fin.ext rfl
        rw [hPred, hCastBridge]
        simp only [tensorPowContract_castSucc]
        have hCastMk :
            (⟨a₀.val, by
              have ha₀lt := a₀.is_lt
              omega⟩ : Fin (n + 2)) = a₀.castSucc := Fin.ext rfl
        have hIH :
            (tensorPowContract T f (n + 1) b₀).comp
                (tensorPowContract T f n a₀)
                (show (1 : ℤ) + 1 = 2 by rfl) +
              (tensorPowContractPrefix T n
                (tensorPowContract T f n a₀)).comp
                (tensorPowContract T f n bp)
                (show (1 : ℤ) + 1 = 2 by rfl) = 0 := by
          simpa only [bp, tensorPowContract_castSucc, hCastMk] using
            ih (a := a₀) (b := b₀) hfar
        change
          (HomComplex.Cochain.tensorRightId
              (tensorPowContract T f (n + 1) b₀) T).comp
              (HomComplex.Cochain.tensorRightId
                (tensorPowContract T f n a₀) T)
              (show (1 : ℤ) + 1 = 2 by rfl) +
            (HomComplex.Cochain.tensorRightId
              (tensorPowContractPrefix T n
                (tensorPowContract T f n a₀)) T).comp
              (HomComplex.Cochain.tensorRightId
                (tensorPowContract T f n bp) T)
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
        have hCastBridge :
            (⟨a₀.castSucc.val, by
              have ha₀lt := a₀.is_lt
              omega⟩ : Fin (n + 3)) = a₀.castSucc.castSucc := Fin.ext rfl
        rw [hPred, hCastBridge]
        simp only [tensorPowContract_last, tensorPowContract_castSucc]
        exact tensorPowContractPrefix_last_disjoint T f n
          (tensorPowContract T f n a₀)

/-- Last-slot overlap cancellation in a general prefix context.  Contracting
the last pair and then the new last pair cancels the second-to-last-then-last
route, by binary anti-associativity through the pentagon. -/
private theorem tensorPowContractLast_overlap_of_antiAssoc
    (T : CochainComplex (ModuleCat R) ℤ)
    (f : HomComplex.Cochain (HomologicalComplex.tensorObj T T) T 1)
    (hAssoc : ((HomComplex.Cochain.ofHom (HomologicalComplex.associator T T T).inv).comp
        (HomComplex.Cochain.tensor f (HomComplex.Cochain.ofHom (𝟙 T)))
        (zero_add (1 + 0))).comp f (by omega : ((1 : ℤ) + 0) + 1 = 2) +
        (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 T)) f).comp f
          (by omega : ((0 : ℤ) + 1) + 1 = 2) = 0)
    [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
      ((curriedTensor (ModuleCat R)).obj X)]
    [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
      ((curriedTensor (ModuleCat R)).flip.obj X)]
    [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
      GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
    (P : CochainComplex (ModuleCat R) ℤ) :
    (HomComplex.Cochain.tensorRightId
          ((HomComplex.Cochain.ofHom (HomologicalComplex.associator P T T).hom).comp
            (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f)
            (zero_add 1)) T).comp
        ((HomComplex.Cochain.ofHom (HomologicalComplex.associator P T T).hom).comp
          (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f)
          (zero_add 1))
        (show (1 : ℤ) + 1 = 2 by rfl) +
      ((HomComplex.Cochain.ofHom
              (HomologicalComplex.associator (HomologicalComplex.tensorObj P T) T T).hom).comp
          (HomComplex.Cochain.tensor
            (HomComplex.Cochain.ofHom (𝟙 (HomologicalComplex.tensorObj P T))) f)
          (zero_add 1)).comp
        ((HomComplex.Cochain.ofHom (HomologicalComplex.associator P T T).hom).comp
          (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f)
          (zero_add 1))
        (show (1 : ℤ) + 1 = 2 by rfl) = 0 := by
  have hAssoc' :
      (HomComplex.Cochain.ofHom (HomologicalComplex.associator T T T).inv).comp
          ((HomComplex.Cochain.tensor f (HomComplex.Cochain.ofHom (𝟙 T))).comp f rfl)
          (zero_add 2) +
        (show HomComplex.Cochain (HomologicalComplex.tensorObj T
            (HomologicalComplex.tensorObj T T)) T 2 from
          (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 T)) f).comp f rfl) = 0 := by
    have h := hAssoc
    rw [HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain] at h
    exact h
  have hidT : (HomComplex.Cochain.ofHom (𝟙 T)).comp (HomComplex.Cochain.ofHom (𝟙 T))
      (zero_add 0) = HomComplex.Cochain.ofHom (𝟙 T) :=
    HomComplex.Cochain.id_comp _
  have hidP : (HomComplex.Cochain.ofHom (𝟙 P)).comp (HomComplex.Cochain.ofHom (𝟙 P))
      (zero_add 0) = HomComplex.Cochain.ofHom (𝟙 P) :=
    HomComplex.Cochain.id_comp _
  have hidPrfl : (HomComplex.Cochain.ofHom (𝟙 P)).comp (HomComplex.Cochain.ofHom (𝟙 P))
      rfl = HomComplex.Cochain.ofHom (𝟙 P) :=
    HomComplex.Cochain.comp_id _
  have hTailA :
      ((1 * 0 : ℤ).negOnePow •
        HomComplex.Cochain.tensor
          ((HomComplex.Cochain.ofHom (𝟙 P)).comp (HomComplex.Cochain.ofHom (𝟙 P)) rfl)
          ((HomComplex.Cochain.tensor f (HomComplex.Cochain.ofHom (𝟙 T))).comp f rfl)) =
      HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P))
        ((HomComplex.Cochain.tensor f (HomComplex.Cochain.ofHom (𝟙 T))).comp f rfl) := by
    simp only [mul_zero, Int.negOnePow_zero, one_smul, hidPrfl]
  have hTailB :
      ((1 * 0 : ℤ).negOnePow •
        HomComplex.Cochain.tensor
          ((HomComplex.Cochain.ofHom (𝟙 P)).comp (HomComplex.Cochain.ofHom (𝟙 P)) rfl)
          ((HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 T)) f).comp f rfl)) =
      HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P))
        ((HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 T)) f).comp f rfl) := by
    simp only [mul_zero, Int.negOnePow_zero, one_smul, hidPrfl]
  have hP'split :
      HomComplex.Cochain.tensorRightId
          ((HomComplex.Cochain.ofHom (HomologicalComplex.associator P T T).hom).comp
            (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f)
            (zero_add 1)) T =
        (HomComplex.Cochain.ofHom
              (HomologicalComplex.tensorHom (HomologicalComplex.associator P T T).hom
                (𝟙 T))).comp
          (HomComplex.Cochain.tensor
            (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f)
            (HomComplex.Cochain.ofHom (𝟙 T)))
          (zero_add (1 + 0)) := by
    conv_lhs =>
      rw [HomComplex.Cochain.tensorRightId_one, ← hidT,
        ← HomComplex.Cochain.ofHom_tensorHom_comp_tensor]
  have hA1 :
      ((HomComplex.Cochain.ofHom
                (HomologicalComplex.tensorHom (HomologicalComplex.associator P T T).hom
                  (𝟙 T))).comp
            (HomComplex.Cochain.tensor
              (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f)
              (HomComplex.Cochain.ofHom (𝟙 T)))
            (zero_add (1 + 0))).comp
          ((HomComplex.Cochain.ofHom (HomologicalComplex.associator P T T).hom).comp
            (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f)
            (zero_add 1))
          (show (1 : ℤ) + 1 = 2 by rfl) =
        (HomComplex.Cochain.ofHom
              (HomologicalComplex.tensorHom (HomologicalComplex.associator P T T).hom
                (𝟙 T))).comp
          ((HomComplex.Cochain.tensor
                (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f)
                (HomComplex.Cochain.ofHom (𝟙 T))).comp
              ((HomComplex.Cochain.ofHom (HomologicalComplex.associator P T T).hom).comp
                (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f)
                (zero_add 1))
              (show (1 : ℤ) + 1 = 2 by rfl))
          (zero_add 2) :=
    HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain _ _ _ _
  have hA2 :
      (HomComplex.Cochain.tensor
              (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f)
              (HomComplex.Cochain.ofHom (𝟙 T))).comp
          ((HomComplex.Cochain.ofHom (HomologicalComplex.associator P T T).hom).comp
            (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f)
            (zero_add 1))
          (show (1 : ℤ) + 1 = 2 by rfl) =
        ((HomComplex.Cochain.tensor
                (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f)
                (HomComplex.Cochain.ofHom (𝟙 T))).comp
              (HomComplex.Cochain.ofHom (HomologicalComplex.associator P T T).hom)
              (add_zero (1 + 0))).comp
            (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f)
            (show (1 : ℤ) + 1 = 2 by rfl) :=
    (HomComplex.Cochain.comp_assoc_of_second_is_zero_cochain _ _ _ _).symm
  have hA3 :
      (HomComplex.Cochain.tensor
              (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f)
              (HomComplex.Cochain.ofHom (𝟙 T))).comp
          (HomComplex.Cochain.ofHom (HomologicalComplex.associator P T T).hom)
          (add_zero (1 + 0)) =
        (HomComplex.Cochain.ofHom
              (HomologicalComplex.associator P (HomologicalComplex.tensorObj T T) T).hom).comp
          (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P))
            (HomComplex.Cochain.tensor f (HomComplex.Cochain.ofHom (𝟙 T))))
          (zero_add (0 + (1 + 0))) :=
    HomComplex.Cochain.tensor_assoc _ _ _
  have hA4 :
      ((HomComplex.Cochain.ofHom
                (HomologicalComplex.associator P (HomologicalComplex.tensorObj T T) T).hom).comp
            (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P))
              (HomComplex.Cochain.tensor f (HomComplex.Cochain.ofHom (𝟙 T))))
            (zero_add (0 + (1 + 0)))).comp
          (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f)
          (show (1 : ℤ) + 1 = 2 by rfl) =
        (HomComplex.Cochain.ofHom
              (HomologicalComplex.associator P (HomologicalComplex.tensorObj T T) T).hom).comp
          ((HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P))
                (HomComplex.Cochain.tensor f (HomComplex.Cochain.ofHom (𝟙 T)))).comp
              (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f)
              rfl)
          (zero_add 2) :=
    HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain _ _ _ _
  have hA5 :
      (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P))
              (HomComplex.Cochain.tensor f (HomComplex.Cochain.ofHom (𝟙 T)))).comp
          (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f)
          rfl =
        (1 * 0 : ℤ).negOnePow •
          HomComplex.Cochain.tensor
            ((HomComplex.Cochain.ofHom (𝟙 P)).comp (HomComplex.Cochain.ofHom (𝟙 P)) rfl)
            ((HomComplex.Cochain.tensor f (HomComplex.Cochain.ofHom (𝟙 T))).comp f rfl) :=
    HomComplex.Cochain.tensor_comp_tensor _ _ _ _
  have hA8a :
      (HomComplex.Cochain.ofHom
              (HomologicalComplex.tensorHom (HomologicalComplex.associator P T T).hom
                (𝟙 T))).comp
          ((HomComplex.Cochain.ofHom
                (HomologicalComplex.associator P (HomologicalComplex.tensorObj T T) T).hom).comp
              (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P))
                ((HomComplex.Cochain.tensor f (HomComplex.Cochain.ofHom (𝟙 T))).comp f rfl))
              (zero_add 2))
          (zero_add 2) =
        ((HomComplex.Cochain.ofHom
                  (HomologicalComplex.tensorHom (HomologicalComplex.associator P T T).hom
                    (𝟙 T))).comp
              (HomComplex.Cochain.ofHom
                (HomologicalComplex.associator P (HomologicalComplex.tensorObj T T) T).hom)
              (add_zero 0)).comp
            (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P))
              ((HomComplex.Cochain.tensor f (HomComplex.Cochain.ofHom (𝟙 T))).comp f rfl))
            (zero_add 2) :=
    (HomComplex.Cochain.comp_assoc_of_second_is_zero_cochain _ _ _ _).symm
  have hA8b :
      (HomComplex.Cochain.ofHom
                (HomologicalComplex.tensorHom (HomologicalComplex.associator P T T).hom
                  (𝟙 T))).comp
            (HomComplex.Cochain.ofHom
              (HomologicalComplex.associator P (HomologicalComplex.tensorObj T T) T).hom)
            (add_zero 0) =
        HomComplex.Cochain.ofHom
          (HomologicalComplex.tensorHom (HomologicalComplex.associator P T T).hom (𝟙 T) ≫
            (HomologicalComplex.associator P (HomologicalComplex.tensorObj T T) T).hom) :=
    (HomComplex.Cochain.ofHom_comp _ _).symm
  have hTerm1 :
      (HomComplex.Cochain.tensorRightId
              ((HomComplex.Cochain.ofHom (HomologicalComplex.associator P T T).hom).comp
                (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f)
                (zero_add 1)) T).comp
            ((HomComplex.Cochain.ofHom (HomologicalComplex.associator P T T).hom).comp
              (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f)
              (zero_add 1))
            (show (1 : ℤ) + 1 = 2 by rfl) =
        (HomComplex.Cochain.ofHom
              (HomologicalComplex.tensorHom (HomologicalComplex.associator P T T).hom (𝟙 T) ≫
                (HomologicalComplex.associator P (HomologicalComplex.tensorObj T T) T).hom)).comp
          (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P))
            ((HomComplex.Cochain.tensor f (HomComplex.Cochain.ofHom (𝟙 T))).comp f rfl))
          (zero_add 2) := by
    rw [hP'split, hA1, hA2, hA3, hA4, hA5, hTailA, hA8a, hA8b]
  have hB1 :
      ((HomComplex.Cochain.ofHom
                  (HomologicalComplex.associator (HomologicalComplex.tensorObj P T) T T).hom).comp
              (HomComplex.Cochain.tensor
                (HomComplex.Cochain.ofHom (𝟙 (HomologicalComplex.tensorObj P T))) f)
              (zero_add 1)).comp
            ((HomComplex.Cochain.ofHom (HomologicalComplex.associator P T T).hom).comp
              (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f)
              (zero_add 1))
            (show (1 : ℤ) + 1 = 2 by rfl) =
          (HomComplex.Cochain.ofHom
                  (HomologicalComplex.associator (HomologicalComplex.tensorObj P T) T T).hom).comp
              ((HomComplex.Cochain.tensor
                  (HomComplex.Cochain.ofHom (𝟙 (HomologicalComplex.tensorObj P T))) f).comp
                ((HomComplex.Cochain.ofHom (HomologicalComplex.associator P T T).hom).comp
                  (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f)
                  (zero_add 1))
                (show (1 : ℤ) + 1 = 2 by rfl))
              (zero_add 2) :=
    HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain _ _ _ _
  have hB2 :
      (HomComplex.Cochain.tensor
                  (HomComplex.Cochain.ofHom (𝟙 (HomologicalComplex.tensorObj P T))) f).comp
            ((HomComplex.Cochain.ofHom (HomologicalComplex.associator P T T).hom).comp
              (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f)
              (zero_add 1))
            (show (1 : ℤ) + 1 = 2 by rfl) =
          ((HomComplex.Cochain.tensor
                    (HomComplex.Cochain.ofHom (𝟙 (HomologicalComplex.tensorObj P T))) f).comp
                (HomComplex.Cochain.ofHom (HomologicalComplex.associator P T T).hom)
                (add_zero (0 + 1))).comp
              (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f)
              (show (1 : ℤ) + 1 = 2 by rfl) :=
    (HomComplex.Cochain.comp_assoc_of_second_is_zero_cochain _ _ _ _).symm
  have hB3 :
      (HomComplex.Cochain.tensor
                  (HomComplex.Cochain.ofHom (𝟙 (HomologicalComplex.tensorObj P T))) f).comp
            (HomComplex.Cochain.ofHom (HomologicalComplex.associator P T T).hom)
            (add_zero (0 + 1)) =
          (HomComplex.Cochain.tensor
                (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P))
                  (HomComplex.Cochain.ofHom (𝟙 T))) f).comp
              (HomComplex.Cochain.ofHom (HomologicalComplex.associator P T T).hom)
              (add_zero (0 + 1)) := by
    rw [← HomComplex.Cochain.tensor_ofHom_id_id]
  have hB4 :
      (HomComplex.Cochain.tensor
                (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P))
                  (HomComplex.Cochain.ofHom (𝟙 T))) f).comp
            (HomComplex.Cochain.ofHom (HomologicalComplex.associator P T T).hom)
            (add_zero (0 + 1)) =
          (HomComplex.Cochain.ofHom
                (HomologicalComplex.associator P T (HomologicalComplex.tensorObj T T)).hom).comp
            (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P))
              (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 T)) f))
            (zero_add (0 + (0 + 1))) :=
    HomComplex.Cochain.tensor_assoc _ _ _
  have hB5 :
      ((HomComplex.Cochain.ofHom
                    (HomologicalComplex.associator P T
                      (HomologicalComplex.tensorObj T T)).hom).comp
                (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P))
                  (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 T)) f))
                (zero_add (0 + (0 + 1)))).comp
              (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f)
              (show (1 : ℤ) + 1 = 2 by rfl) =
            (HomComplex.Cochain.ofHom
                  (HomologicalComplex.associator P T
                    (HomologicalComplex.tensorObj T T)).hom).comp
                ((HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P))
                    (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 T)) f)).comp
                  (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f)
                  rfl)
                (zero_add 2) :=
    HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain _ _ _ _
  have hB6 :
      (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P))
                  (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 T)) f)).comp
              (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f)
              rfl =
            (1 * 0 : ℤ).negOnePow •
              HomComplex.Cochain.tensor
                ((HomComplex.Cochain.ofHom (𝟙 P)).comp (HomComplex.Cochain.ofHom (𝟙 P)) rfl)
                ((HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 T)) f).comp f rfl) :=
    HomComplex.Cochain.tensor_comp_tensor _ _ _ _
  have hB8a :
      (HomComplex.Cochain.ofHom
              (HomologicalComplex.associator (HomologicalComplex.tensorObj P T) T T).hom).comp
          ((HomComplex.Cochain.ofHom
                (HomologicalComplex.associator P T (HomologicalComplex.tensorObj T T)).hom).comp
              (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P))
                ((HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 T)) f).comp f rfl))
              (zero_add 2))
          (zero_add 2) =
        ((HomComplex.Cochain.ofHom
                  (HomologicalComplex.associator (HomologicalComplex.tensorObj P T) T T).hom).comp
              (HomComplex.Cochain.ofHom
                (HomologicalComplex.associator P T (HomologicalComplex.tensorObj T T)).hom)
              (add_zero 0)).comp
            (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P))
              ((HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 T)) f).comp f rfl))
            (zero_add 2) :=
    (HomComplex.Cochain.comp_assoc_of_second_is_zero_cochain _ _ _ _).symm
  have hB8b :
      (HomComplex.Cochain.ofHom
                (HomologicalComplex.associator (HomologicalComplex.tensorObj P T) T T).hom).comp
            (HomComplex.Cochain.ofHom
              (HomologicalComplex.associator P T (HomologicalComplex.tensorObj T T)).hom)
            (add_zero 0) =
        HomComplex.Cochain.ofHom
          ((HomologicalComplex.associator (HomologicalComplex.tensorObj P T) T T).hom ≫
            (HomologicalComplex.associator P T (HomologicalComplex.tensorObj T T)).hom) :=
    (HomComplex.Cochain.ofHom_comp _ _).symm
  have hTerm2 :
      ((HomComplex.Cochain.ofHom
                  (HomologicalComplex.associator (HomologicalComplex.tensorObj P T) T T).hom).comp
              (HomComplex.Cochain.tensor
                (HomComplex.Cochain.ofHom (𝟙 (HomologicalComplex.tensorObj P T))) f)
              (zero_add 1)).comp
            ((HomComplex.Cochain.ofHom (HomologicalComplex.associator P T T).hom).comp
              (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P)) f)
              (zero_add 1))
            (show (1 : ℤ) + 1 = 2 by rfl) =
        (HomComplex.Cochain.ofHom
              ((HomologicalComplex.associator (HomologicalComplex.tensorObj P T) T T).hom ≫
                (HomologicalComplex.associator P T (HomologicalComplex.tensorObj T T)).hom)).comp
          (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P))
            ((HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 T)) f).comp f rfl))
          (zero_add 2) := by
    rw [hB1, hB2, hB3, hB4, hB5, hB6, hTailB, hB8a, hB8b]
  have hPent :
      HomologicalComplex.tensorHom (HomologicalComplex.associator P T T).hom (𝟙 T) ≫
          (HomologicalComplex.associator P (HomologicalComplex.tensorObj T T) T).hom ≫
          HomologicalComplex.tensorHom (𝟙 P) (HomologicalComplex.associator T T T).hom =
        (HomologicalComplex.associator (HomologicalComplex.tensorObj P T) T T).hom ≫
          (HomologicalComplex.associator P T (HomologicalComplex.tensorObj T T)).hom :=
    MonoidalCategory.pentagon P T T T
  have hHead :
      HomologicalComplex.tensorHom (HomologicalComplex.associator P T T).hom (𝟙 T) ≫
          (HomologicalComplex.associator P (HomologicalComplex.tensorObj T T) T).hom =
        ((HomologicalComplex.associator (HomologicalComplex.tensorObj P T) T T).hom ≫
            (HomologicalComplex.associator P T (HomologicalComplex.tensorObj T T)).hom) ≫
          HomologicalComplex.tensorHom (𝟙 P) (HomologicalComplex.associator T T T).inv := by
    have h := congrArg (· ≫ HomologicalComplex.tensorHom (𝟙 P)
      (HomologicalComplex.associator T T T).inv) hPent
    simp only [Category.assoc, HomologicalComplex.tensorHom_comp_tensorHom, Iso.hom_inv_id,
      HomologicalComplex.tensorHom_id_id, Category.comp_id] at h
    rw [← Category.assoc] at h
    exact h
  have hFuse :
      (HomComplex.Cochain.ofHom
              (HomologicalComplex.tensorHom (𝟙 P)
                (HomologicalComplex.associator T T T).inv)).comp
          (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 P))
            ((HomComplex.Cochain.tensor f (HomComplex.Cochain.ofHom (𝟙 T))).comp f rfl))
          (zero_add 2) =
        HomComplex.Cochain.tensor
          ((HomComplex.Cochain.ofHom (𝟙 P)).comp (HomComplex.Cochain.ofHom (𝟙 P)) (zero_add 0))
          ((HomComplex.Cochain.ofHom (HomologicalComplex.associator T T T).inv).comp
            ((HomComplex.Cochain.tensor f (HomComplex.Cochain.ofHom (𝟙 T))).comp f rfl)
            (zero_add 2)) :=
    HomComplex.Cochain.ofHom_tensorHom_comp_tensor _ _ _ _
  rw [hTerm1, hTerm2, hHead, HomComplex.Cochain.ofHom_comp,
    HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain, hFuse, hidP,
    ← HomComplex.Cochain.comp_add, ← HomComplex.Cochain.tensor_add_right, hAssoc',
    HomComplex.Cochain.tensor_zero_right, HomComplex.Cochain.comp_zero]

/-- Overlap cancellation at the final slot is the prefix-context instance. -/
private theorem tensorPowContract_overlap_of_antiAssoc_last
    (T : CochainComplex (ModuleCat R) ℤ)
    (f : HomComplex.Cochain (HomologicalComplex.tensorObj T T) T 1)
    (hAssoc : ((HomComplex.Cochain.ofHom (HomologicalComplex.associator T T T).inv).comp
        (HomComplex.Cochain.tensor f (HomComplex.Cochain.ofHom (𝟙 T)))
        (zero_add (1 + 0))).comp f (by omega : ((1 : ℤ) + 0) + 1 = 2) +
        (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 T)) f).comp f
          (by omega : ((0 : ℤ) + 1) + 1 = 2) = 0)
    [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
      ((curriedTensor (ModuleCat R)).obj X)]
    [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
      ((curriedTensor (ModuleCat R)).flip.obj X)]
    [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
      GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
    (n : ℕ) :
    (tensorPowContract T f (n + 1) ⟨n, by omega⟩).comp
        (tensorPowContract T f n (Fin.last n))
        (show (1 : ℤ) + 1 = 2 by rfl) +
      (tensorPowContract T f (n + 1) ⟨n + 1, by omega⟩).comp
        (tensorPowContract T f n (Fin.last n))
        (show (1 : ℤ) + 1 = 2 by rfl) = 0 := by
  have hCast : (⟨n, by omega⟩ : Fin (n + 2)) = (Fin.last n).castSucc := Fin.ext rfl
  have hLast : (⟨n + 1, by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) := Fin.ext rfl
  rw [hCast, hLast]
  simp only [tensorPowContract_castSucc, tensorPowContract_last,
    tensorPowContractPrefix_eq_tensorRightId]
  exact tensorPowContractLast_overlap_of_antiAssoc T f hAssoc (tensorPowObj T n)

/-- Overlap cancellation for generic tensor-power contractions.  Contracting
at `s` after contracting at `s` or `s + 1` in the longer word gives cancelling
pairs, by binary anti-associativity. -/
theorem tensorPowContract_overlap_of_antiAssoc
    (T : CochainComplex (ModuleCat R) ℤ)
    (f : HomComplex.Cochain (HomologicalComplex.tensorObj T T) T 1)
    (hAssoc : ((HomComplex.Cochain.ofHom (HomologicalComplex.associator T T T).inv).comp
        (HomComplex.Cochain.tensor f (HomComplex.Cochain.ofHom (𝟙 T)))
        (zero_add (1 + 0))).comp f (by omega : ((1 : ℤ) + 0) + 1 = 2) +
        (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 T)) f).comp f
          (by omega : ((0 : ℤ) + 1) + 1 = 2) = 0)
    [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
      ((curriedTensor (ModuleCat R)).obj X)]
    [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
      ((curriedTensor (ModuleCat R)).flip.obj X)]
    [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
      GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
    (n : ℕ) (s : Fin (n + 1)) :
    (tensorPowContract T f (n + 1) ⟨s.val, by have hs := s.is_lt; omega⟩).comp
        (tensorPowContract T f n s)
        (show (1 : ℤ) + 1 = 2 by rfl) +
      (tensorPowContract T f (n + 1) ⟨s.val + 1, by have hs := s.is_lt; omega⟩).comp
        (tensorPowContract T f n s)
        (show (1 : ℤ) + 1 = 2 by rfl) = 0 := by
  induction n with
  | zero =>
      rcases Fin.eq_castSucc_or_eq_last s with ⟨j, rfl⟩ | rfl
      · exact absurd j.is_lt (Nat.not_lt_zero _)
      · exact tensorPowContract_overlap_of_antiAssoc_last T f hAssoc 0
  | succ n ih =>
      rcases Fin.eq_castSucc_or_eq_last s with ⟨j, rfl⟩ | rfl
      · have hBridge1 :
            (⟨j.castSucc.val, by have hj := j.is_lt; omega⟩ : Fin (n + 3)) =
              (⟨j.val, by have hj := j.is_lt; omega⟩ : Fin (n + 2)).castSucc :=
            Fin.ext rfl
        have hBridge2 :
            (⟨j.castSucc.val + 1, by have hj := j.is_lt; omega⟩ : Fin (n + 3)) =
              (⟨j.val + 1, by have hj := j.is_lt; omega⟩ : Fin (n + 2)).castSucc :=
            Fin.ext rfl
        rw [hBridge1, hBridge2]
        simp only [tensorPowContract_castSucc]
        change
          (HomComplex.Cochain.tensorRightId
              (tensorPowContract T f (n + 1) ⟨j.val, by have hj := j.is_lt; omega⟩) T).comp
            (HomComplex.Cochain.tensorRightId (tensorPowContract T f n j) T)
            (show (1 : ℤ) + 1 = 2 by rfl) +
          (HomComplex.Cochain.tensorRightId
              (tensorPowContract T f (n + 1) ⟨j.val + 1, by have hj := j.is_lt; omega⟩) T).comp
            (HomComplex.Cochain.tensorRightId (tensorPowContract T f n j) T)
            (show (1 : ℤ) + 1 = 2 by rfl) = 0
        have hIH :
            (tensorPowContract T f (n + 1) ⟨j.val, by have hj := j.is_lt; omega⟩).comp
                (tensorPowContract T f n j)
                (show (1 : ℤ) + 1 = 2 by rfl) +
              (tensorPowContract T f (n + 1) ⟨j.val + 1, by have hj := j.is_lt; omega⟩).comp
                (tensorPowContract T f n j)
                (show (1 : ℤ) + 1 = 2 by rfl) = 0 :=
          ih j
        rw [HomComplex.Cochain.tensorRightId_comp, HomComplex.Cochain.tensorRightId_comp,
          ← HomComplex.Cochain.tensorRightId_add, hIH, HomComplex.Cochain.tensorRightId_zero]
      · exact tensorPowContract_overlap_of_antiAssoc_last T f hAssoc (n + 1)

end CochainComplex

namespace CochainComplex

variable {R : Type*} [CommRing R]

variable [∀ (X₁ X₂ : GradedObject ℤ (ModuleCat R)), GradedObject.HasTensor X₁ X₂]
variable [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
variable [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

/- Differential-compatibility (`δ`-cocycle) lemmas for recursive contraction:
last-slot, prefix, and general positions. Dual of the `tensorPowInsert_δ`
family; generic in `T f`, with the binary contraction cocycle hypothesis as
the only input. -/

/-- Last-slot contraction is a cocycle when the binary contraction is, by
`δ_ofHom_comp` plus Leibniz `tensor_δ_v` with `δ_ofHom`. Generic in `T f`. -/
public theorem tensorPowContractLast_δ
    (T : CochainComplex (ModuleCat R) ℤ)
    (f : HomComplex.Cochain (HomologicalComplex.tensorObj T T) T 1)
    (hf : HomComplex.δ 1 2 f = 0) (n : ℕ) :
    HomComplex.δ 1 2 (tensorPowContractLast T f n) = 0 := by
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
      ((HomComplex.Cochain.ofHom
          (HomologicalComplex.associator (tensorPowObj T n) T T).hom).comp
        (HomComplex.Cochain.tensor
          (HomComplex.Cochain.ofHom (𝟙 (tensorPowObj T n))) f)
        (zero_add (0 + 1))) = 0 := by
    rw [HomComplex.δ_ofHom_comp, hTensor, HomComplex.Cochain.comp_zero]
  unfold tensorPowContractLast
  exact hComp

omit [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃] in
/-- Prefix contraction is a cocycle when the inner contraction is, by
`tensorRightId_one` plus Leibniz `tensor_δ_v` with `δ_ofHom`. Generic. -/
public theorem tensorPowContractPrefix_δ
    (T : CochainComplex (ModuleCat R) ℤ) (n : ℕ)
    (g : HomComplex.Cochain (tensorPowObj T (n + 2))
      (tensorPowObj T (n + 1)) 1)
    (hg : HomComplex.δ 1 2 g = 0) :
    HomComplex.δ 1 2 (tensorPowContractPrefix T n g) = 0 := by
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
  rw [tensorPowContractPrefix_eq_tensorRightId,
    HomComplex.Cochain.tensorRightId_one]
  exact hTensor

/-- Every recursive contraction is a cocycle when the binary contraction is, by
induction on `n` splitting last-slot and prefix positions. Generic. -/
public theorem tensorPowContract_δ
    (T : CochainComplex (ModuleCat R) ℤ)
    (f : HomComplex.Cochain (HomologicalComplex.tensorObj T T) T 1)
    (hf : HomComplex.δ 1 2 f = 0) (n : ℕ) (k : Fin (n + 1)) :
    HomComplex.δ 1 2 (tensorPowContract T f n k) = 0 := by
  induction n with
  | zero =>
      have h0 : tensorPowContract T f 0 k = tensorPowContractLast T f 0 := rfl
      rw [h0]
      exact tensorPowContractLast_δ T f hf 0
  | succ n ih =>
      rw [tensorPowContract]
      split
      · exact tensorPowContractLast_δ T f hf (n + 1)
      · rename_i hk
        exact tensorPowContractPrefix_δ T n _ (ih _)

end CochainComplex
