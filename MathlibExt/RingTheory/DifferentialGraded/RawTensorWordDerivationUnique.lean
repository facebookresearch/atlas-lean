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

public import MathlibExt.Algebra.Homology.HomComplexCoproducts
public import MathlibExt.Algebra.Homology.TensorCochainCoherence
public import MathlibExt.CategoryTheory.Monoidal.TensorWord
public import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
# Relative derivations on tensor words

A homogeneous relative derivation of any integer degree is determined by
its unit and generator values. The two endpoint cochains have degree zero.
The proof compares each finite tensor power and then uses the original
coproduct inclusions to compare the whole word carrier.

For a multiplicative raw cochain, both its internal Hom differential and
postcomposition with a degree-one derivation obey the relative Leibniz
rule. Their difference vanishes when its unit and generator values vanish.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalCategory.TensorWord
open CochainComplex.HomComplex

namespace CochainComplex

universe u

variable {R : Type u} [CommRing R]

private theorem raw_precomp_iso_injective
    {P Q A : CochainComplex (ModuleCat.{u} R) ℤ} (e : P ≅ Q) (d : ℤ)
    {α β : Cochain P A d}
    (h : (Cochain.ofHom e.inv).comp α (zero_add d) =
      (Cochain.ofHom e.inv).comp β (zero_add d)) : α = β := by
  have hh := congrArg (fun z : Cochain Q A d =>
    (Cochain.ofHom e.hom).comp z (zero_add d)) h
  simpa only [← Cochain.comp_assoc_of_first_is_zero_cochain,
    ← Cochain.ofHom_comp, Iso.hom_inv_id, Cochain.id_comp] using hh

private theorem raw_tensor_δ_zero_v
    {K L : CochainComplex (ModuleCat.{u} R) ℤ}
    [GradedObject.HasTensor K.X K.X] [GradedObject.HasTensor L.X L.X]
    (F : Cochain K L 0) (p q : ℤ) (hpq : p + 1 = q) :
    (δ 0 1 (Cochain.tensor F F)).v p q hpq =
      (Cochain.tensor (δ 0 1 F) F).v p q (by omega) +
        (Cochain.tensor F (δ 0 1 F)).v p q (by omega) := by
  have h := Cochain.tensor_δ_v (m := 0) (n := 0) F F p q (by omega)
  change (δ 0 1 (Cochain.tensor F F)).v p q hpq =
    (Cochain.tensor (δ 0 1 F) F).v p q (by omega) +
      (0 : ℤ).negOnePow •
        (Cochain.tensor F (δ 0 1 F)).v p q (by omega) at h
  simpa only [Int.negOnePow_zero, one_smul] using h

variable [∀ X Y : GradedObject ℤ (ModuleCat.{u} R), GradedObject.HasTensor X Y]

private theorem raw_tensor_sub_left
    {P Q A B : CochainComplex (ModuleCat.{u} R) ℤ} {m n : ℤ}
    (D E : Cochain P A m) (f : Cochain Q B n) :
    Cochain.tensor (D - E) f = Cochain.tensor D f - Cochain.tensor E f := by
  apply (eq_sub_iff_add_eq).2
  rw [← Cochain.tensor_add_left, sub_add_cancel]

private theorem raw_tensor_sub_right
    {P Q A B : CochainComplex (ModuleCat.{u} R) ℤ} {m n : ℤ}
    (g : Cochain P A m) (D E : Cochain Q B n) :
    Cochain.tensor g (D - E) = Cochain.tensor g D - Cochain.tensor g E := by
  apply (eq_sub_iff_add_eq).2
  rw [← Cochain.tensor_add_right, sub_add_cancel]

variable [∀ X : ModuleCat.{u} R,
  PreservesColimit (Functor.empty.{0} (ModuleCat.{u} R))
    ((curriedTensor (ModuleCat.{u} R)).obj X)]
variable [∀ X : ModuleCat.{u} R,
  PreservesColimit (Functor.empty.{0} (ModuleCat.{u} R))
    ((curriedTensor (ModuleCat.{u} R)).flip.obj X)]
variable [∀ W X Y Z : GradedObject ℤ (ModuleCat.{u} R),
  GradedObject.HasTensor₄ObjExt W X Y Z]
variable [∀ X Y Z : GradedObject ℤ (ModuleCat.{u} R),
  GradedObject.HasGoodTensor₁₂Tensor X Y Z]
variable [∀ X Y Z : GradedObject ℤ (ModuleCat.{u} R),
  GradedObject.HasGoodTensorTensor₂₃ X Y Z]
variable [∀ X : CochainComplex (ModuleCat.{u} R) ℤ,
  PreservesColimitsOfShape (Discrete ℕ) (tensorLeft X)]
variable [∀ X : CochainComplex (ModuleCat.{u} R) ℤ,
  PreservesColimitsOfShape (Discrete ℕ) (tensorRight X)]

/-- Raw relative derivations of any integer degree are determined on
the whole word carrier by actual unit and generator values. The two fixed
endpoint cochains are degree zero, not assumed chain maps. -/
theorem rawTensorWordDerivation_unique
    (X : CochainComplex (ModuleCat.{u} R) ℤ)
    (M : Mon (CochainComplex (ModuleCat.{u} R) ℤ)) (d : ℤ)
    (f g : Cochain (tensorWordObj X) M.X 0)
    (D E : Cochain (tensorWordObj X) M.X d)
    (hD : (Cochain.ofHom (tensorWordMul X)).comp D (zero_add d) =
      (Cochain.tensor D f).comp (Cochain.ofHom (MonObj.mul (X := M.X))) (by omega) +
        (Cochain.tensor g D).comp (Cochain.ofHom (MonObj.mul (X := M.X))) (by omega))
    (hE : (Cochain.ofHom (tensorWordMul X)).comp E (zero_add d) =
      (Cochain.tensor E f).comp (Cochain.ofHom (MonObj.mul (X := M.X))) (by omega) +
        (Cochain.tensor g E).comp (Cochain.ofHom (MonObj.mul (X := M.X))) (by omega))
    (hunit : (Cochain.ofHom (tensorWordOne X)).comp D (zero_add d) =
      (Cochain.ofHom (tensorWordOne X)).comp E (zero_add d))
    (hgen : (Cochain.ofHom (tensorWordGenerator X)).comp D (zero_add d) =
      (Cochain.ofHom (tensorWordGenerator X)).comp E (zero_add d)) : D = E := by
  have h1 : (Cochain.ofHom (tensorWordι X 1)).comp D (zero_add d) =
      (Cochain.ofHom (tensorWordι X 1)).comp E (zero_add d) := by
    have hgen' :
        (Cochain.ofHom ((λ_ X).inv ≫ tensorWordι X 1)).comp D (zero_add d) =
          (Cochain.ofHom ((λ_ X).inv ≫ tensorWordι X 1)).comp E (zero_add d) := by
      simpa only [tensorWordGenerator, Nat.zero_add] using hgen
    have hcomp (z : Cochain (tensorWordObj X) M.X d) :
        (Cochain.ofHom ((λ_ X).inv ≫ tensorWordι X 1)).comp z (zero_add d) =
          (Cochain.ofHom (λ_ X).inv).comp
            ((Cochain.ofHom (tensorWordι X 1)).comp z (zero_add d)) (zero_add d) := by
      have hh := congrArg (fun a : Cochain X (tensorWordObj X) 0 =>
        a.comp z (zero_add d)) (Cochain.ofHom_comp (λ_ X).inv (tensorWordι X 1))
      exact hh.trans (Cochain.comp_assoc_of_first_is_zero_cochain
        (Cochain.ofHom (λ_ X).inv) (Cochain.ofHom (tensorWordι X 1)) z (zero_add d))
    apply raw_precomp_iso_injective (λ_ X) d
    exact (hcomp D).symm.trans (hgen'.trans (hcomp E))
  have hword : ∀ n : ℕ,
      (Cochain.ofHom (tensorWordι X n)).comp D (zero_add d) =
        (Cochain.ofHom (tensorWordι X n)).comp E (zero_add d) := by
    intro n
    induction n with
    | zero => exact hunit
    | succ n ih =>
        have hd := congrArg (fun z : Cochain
          (HomologicalComplex.tensorObj (tensorWordObj X) (tensorWordObj X)) M.X d =>
          (Cochain.ofHom
            (HomologicalComplex.tensorHom (tensorWordι X n) (tensorWordι X 1))).comp
              z (zero_add d)) hD
        have he := congrArg (fun z : Cochain
          (HomologicalComplex.tensorObj (tensorWordObj X) (tensorWordObj X)) M.X d =>
          (Cochain.ofHom
            (HomologicalComplex.tensorHom (tensorWordι X n) (tensorWordι X 1))).comp
              z (zero_add d)) hE
        simp only [Cochain.comp_add,
          ← Cochain.comp_assoc_of_first_is_zero_cochain,
          Cochain.ofHom_tensorHom_comp_tensor, ← Cochain.ofHom_comp] at hd he
        rw [ih, h1] at hd
        have hpair := hd.trans he.symm
        have hmul : HomologicalComplex.tensorHom
            (tensorWordι X n) (tensorWordι X 1) ≫ tensorWordMul X =
            (CategoryTheory.MonoidalCategory.TensorPower.tensorPowAddIso X n 1).inv ≫
              tensorWordι X (n + 1) := tensorWordMul_ι X n 1
        apply raw_precomp_iso_injective
          (CategoryTheory.MonoidalCategory.TensorPower.tensorPowAddIso X n 1) d
        simpa only [hmul, Cochain.ofHom_comp,
          Cochain.comp_assoc_of_first_is_zero_cochain] using hpair
  apply Cochain.ext_of_precomp_sigma_ι (K := fun n : ℕ =>
    CategoryTheory.MonoidalCategory.TensorPower.tensorPowObj X n) _ _
  intro n
  exact hword n

/-- A genuine raw relative derivation with zero unit and generator is
zero at every word length, for any integer degree. Its Leibniz law must
be proved from the actual operators before this theorem is applied. -/
theorem rawTensorWordDerivation_zero
    (X : CochainComplex (ModuleCat.{u} R) ℤ)
    (M : Mon (CochainComplex (ModuleCat.{u} R) ℤ)) (d : ℤ)
    (f g : Cochain (tensorWordObj X) M.X 0)
    (D : Cochain (tensorWordObj X) M.X d)
    (hD : (Cochain.ofHom (tensorWordMul X)).comp D (zero_add d) =
      (Cochain.tensor D f).comp (Cochain.ofHom (MonObj.mul (X := M.X))) (by omega) +
        (Cochain.tensor g D).comp (Cochain.ofHom (MonObj.mul (X := M.X))) (by omega))
    (hunit : (Cochain.ofHom (tensorWordOne X)).comp D (zero_add d) = 0)
    (hgen : (Cochain.ofHom (tensorWordGenerator X)).comp D (zero_add d) = 0) : D = 0 := by
  apply rawTensorWordDerivation_unique X M d f g D 0 hD
  · simp only [Cochain.comp_zero, Cochain.tensor_zero_left,
      Cochain.tensor_zero_right, Cochain.zero_comp, add_zero]
  · simpa only [Cochain.comp_zero] using hunit
  · simpa only [Cochain.comp_zero] using hgen

/-- Subtracting two raw relative derivations with the same endpoints
preserves their actual Leibniz law. In particular, a differential defect
must inherit this law from its two concrete operators. -/
theorem rawTensorWordDerivation_sub_leibniz
    (X : CochainComplex (ModuleCat.{u} R) ℤ)
    (M : Mon (CochainComplex (ModuleCat.{u} R) ℤ)) (d : ℤ)
    (f g : Cochain (tensorWordObj X) M.X 0)
    (D E : Cochain (tensorWordObj X) M.X d)
    (hD : (Cochain.ofHom (tensorWordMul X)).comp D (zero_add d) =
      (Cochain.tensor D f).comp (Cochain.ofHom (MonObj.mul (X := M.X))) (by omega) +
        (Cochain.tensor g D).comp (Cochain.ofHom (MonObj.mul (X := M.X))) (by omega))
    (hE : (Cochain.ofHom (tensorWordMul X)).comp E (zero_add d) =
      (Cochain.tensor E f).comp (Cochain.ofHom (MonObj.mul (X := M.X))) (by omega) +
        (Cochain.tensor g E).comp (Cochain.ofHom (MonObj.mul (X := M.X))) (by omega)) :
    (Cochain.ofHom (tensorWordMul X)).comp (D - E) (zero_add d) =
      (Cochain.tensor (D - E) f).comp
          (Cochain.ofHom (MonObj.mul (X := M.X))) (by omega) +
        (Cochain.tensor g (D - E)).comp
          (Cochain.ofHom (MonObj.mul (X := M.X))) (by omega) := by
  rw [Cochain.comp_sub, hD, hE, raw_tensor_sub_left, raw_tensor_sub_right,
    Cochain.sub_comp, Cochain.sub_comp]
  simp only [sub_eq_add_neg, neg_add]
  ac_rfl

/-- The internal Hom differential of a multiplicative raw degree-zero
cochain is a relative derivation along that same cochain. Multiplication
compatibility is an actual equality of raw cochains, with no closedness
or bundled algebra morphism assumed. -/
theorem rawTensorWordMap_δ_leibniz
    (X : CochainComplex (ModuleCat.{u} R) ℤ)
    (M : Mon (CochainComplex (ModuleCat.{u} R) ℤ))
    (F : Cochain (tensorWordObj X) M.X 0)
    (hmul : (Cochain.ofHom (tensorWordMul X)).comp F (zero_add 0) =
      (Cochain.tensor F F).comp
        (Cochain.ofHom (MonObj.mul (X := M.X))) (zero_add 0)) :
    (Cochain.ofHom (tensorWordMul X)).comp (δ 0 1 F) (zero_add 1) =
      (Cochain.tensor (δ 0 1 F) F).comp
          (Cochain.ofHom (MonObj.mul (X := M.X))) (add_zero 1) +
        (Cochain.tensor F (δ 0 1 F)).comp
          (Cochain.ofHom (MonObj.mul (X := M.X))) (add_zero 1) := by
  have hh := congrArg (δ 0 1) hmul
  rw [δ_ofHom_comp, δ_comp_ofHom] at hh
  refine hh.trans ?_
  apply Cochain.ext
  intro p q hpq
  have hv : (δ 0 1 (Cochain.tensor F F)).v p q hpq =
      (Cochain.tensor (δ 0 1 F) F).v p q (by omega) +
        (Cochain.tensor F (δ 0 1 F)).v p q (by omega) := by
    exact raw_tensor_δ_zero_v (K := tensorWordObj X) (L := M.X) F p q hpq
  rw [Cochain.add_v]
  rw [Cochain.comp_v (δ 0 1 (Cochain.tensor F F))
    (Cochain.ofHom (MonObj.mul (X := M.X))) (add_zero 1) p q q hpq (add_zero q)]
  rw [Cochain.comp_v (Cochain.tensor (δ 0 1 F) F)
    (Cochain.ofHom (MonObj.mul (X := M.X)))
    (by omega : ((1 : ℤ) + 0) + 0 = 1) p q q (by omega) (add_zero q)]
  rw [Cochain.comp_v (Cochain.tensor F (δ 0 1 F))
    (Cochain.ofHom (MonObj.mul (X := M.X)))
    (by omega : ((0 : ℤ) + 1) + 0 = 1) p q q (by omega) (add_zero q)]
  rw [hv, Preadditive.add_comp]

/-- Postcomposing an actual degree-one carrier derivation with a
multiplicative raw degree-zero cochain gives a relative derivation along
that cochain. The source law concerns the carrier operator itself and
does not assert its compatibility with the target differential. -/
theorem rawTensorWordDerivation_comp_leibniz
    (X : CochainComplex (ModuleCat.{u} R) ℤ)
    (M : Mon (CochainComplex (ModuleCat.{u} R) ℤ))
    (F : Cochain (tensorWordObj X) M.X 0)
    (I : Cochain (tensorWordObj X) (tensorWordObj X) 1)
    (hmul : (Cochain.ofHom (tensorWordMul X)).comp F (zero_add 0) =
      (Cochain.tensor F F).comp
        (Cochain.ofHom (MonObj.mul (X := M.X))) (zero_add 0))
    (hI : (Cochain.ofHom (tensorWordMul X)).comp I (zero_add 1) =
      (Cochain.tensor I (Cochain.ofHom (𝟙 (tensorWordObj X)))).comp
          (Cochain.ofHom (tensorWordMul X)) (add_zero 1) +
        (Cochain.tensor (Cochain.ofHom (𝟙 (tensorWordObj X))) I).comp
          (Cochain.ofHom (tensorWordMul X)) (add_zero 1)) :
    (Cochain.ofHom (tensorWordMul X)).comp (I.comp F (add_zero 1)) (zero_add 1) =
      (Cochain.tensor (I.comp F (add_zero 1)) F).comp
          (Cochain.ofHom (MonObj.mul (X := M.X))) (add_zero 1) +
        (Cochain.tensor F (I.comp F (add_zero 1))).comp
          (Cochain.ofHom (MonObj.mul (X := M.X))) (add_zero 1) := by
  have hL : ((Cochain.tensor I (Cochain.ofHom (𝟙 (tensorWordObj X)))).comp
        (Cochain.ofHom (tensorWordMul X)) (add_zero 1)).comp F (add_zero 1) =
      (Cochain.tensor (I.comp F (add_zero 1)) F).comp
        (Cochain.ofHom (MonObj.mul (X := M.X))) (add_zero 1) := by
    rw [Cochain.comp_assoc_of_second_is_zero_cochain, hmul,
      ← Cochain.comp_assoc_of_third_is_zero_cochain]
    have ht := Cochain.tensor_comp_tensor I F
      (Cochain.ofHom (𝟙 (tensorWordObj X))) F
    simpa only [zero_mul, Int.negOnePow_zero, one_smul, Cochain.id_comp] using
      congrArg (fun z : Cochain
        (HomologicalComplex.tensorObj (tensorWordObj X) (tensorWordObj X))
        (HomologicalComplex.tensorObj M.X M.X) 1 =>
          z.comp (Cochain.ofHom (MonObj.mul (X := M.X))) (add_zero 1)) ht
  have hR : ((Cochain.tensor (Cochain.ofHom (𝟙 (tensorWordObj X))) I).comp
        (Cochain.ofHom (tensorWordMul X)) (add_zero 1)).comp F (add_zero 1) =
      (Cochain.tensor F (I.comp F (add_zero 1))).comp
        (Cochain.ofHom (MonObj.mul (X := M.X))) (add_zero 1) := by
    rw [Cochain.comp_assoc_of_second_is_zero_cochain, hmul,
      ← Cochain.comp_assoc_of_third_is_zero_cochain]
    have ht := Cochain.tensor_comp_tensor
      (Cochain.ofHom (𝟙 (tensorWordObj X))) F I F
    simpa only [zero_mul, Int.negOnePow_zero, one_smul, Cochain.id_comp] using
      congrArg (fun z : Cochain
        (HomologicalComplex.tensorObj (tensorWordObj X) (tensorWordObj X))
        (HomologicalComplex.tensorObj M.X M.X) 1 =>
          z.comp (Cochain.ofHom (MonObj.mul (X := M.X))) (add_zero 1)) ht
  rw [← Cochain.comp_assoc_of_first_is_zero_cochain, hI, Cochain.add_comp, hL, hR]

/-- Multiplication, the actual unit, and a literal generator equation
force equality of the internal Hom differential and the postcomposed
carrier derivation on every word. The proof derives the structural law
of their subtraction before applying all-word derivation uniqueness. -/
theorem rawTensorWordMap_δ_eq_comp_of_generator
    (X : CochainComplex (ModuleCat.{u} R) ℤ)
    (M : Mon (CochainComplex (ModuleCat.{u} R) ℤ))
    (F : Cochain (tensorWordObj X) M.X 0)
    (I : Cochain (tensorWordObj X) (tensorWordObj X) 1)
    (hmul : (Cochain.ofHom (tensorWordMul X)).comp F (zero_add 0) =
      (Cochain.tensor F F).comp
        (Cochain.ofHom (MonObj.mul (X := M.X))) (zero_add 0))
    (hunit : (Cochain.ofHom (tensorWordOne X)).comp F (zero_add 0) =
      Cochain.ofHom (MonObj.one (X := M.X)))
    (hI : (Cochain.ofHom (tensorWordMul X)).comp I (zero_add 1) =
      (Cochain.tensor I (Cochain.ofHom (𝟙 (tensorWordObj X)))).comp
          (Cochain.ofHom (tensorWordMul X)) (add_zero 1) +
        (Cochain.tensor (Cochain.ofHom (𝟙 (tensorWordObj X))) I).comp
          (Cochain.ofHom (tensorWordMul X)) (add_zero 1))
    (hIunit : (Cochain.ofHom (tensorWordOne X)).comp I (zero_add 1) = 0)
    (hgen : (Cochain.ofHom (tensorWordGenerator X)).comp (δ 0 1 F) (zero_add 1) =
      (Cochain.ofHom (tensorWordGenerator X)).comp (I.comp F (add_zero 1))
        (zero_add 1)) :
    δ 0 1 F = I.comp F (add_zero 1) := by
  have hδunit : (Cochain.ofHom (tensorWordOne X)).comp (δ 0 1 F) (zero_add 1) =
      0 := by
    have hh := congrArg (δ 0 1) hunit
    simpa only [δ_ofHom_comp, δ_ofHom] using hh
  have hIFunit : (Cochain.ofHom (tensorWordOne X)).comp
      (I.comp F (add_zero 1)) (zero_add 1) = 0 := by
    rw [← Cochain.comp_assoc_of_first_is_zero_cochain, hIunit, Cochain.zero_comp]
  have hdefect := rawTensorWordDerivation_sub_leibniz X M 1 F F
    (δ 0 1 F) (I.comp F (add_zero 1))
    (rawTensorWordMap_δ_leibniz X M F hmul)
    (rawTensorWordDerivation_comp_leibniz X M F I hmul hI)
  apply sub_eq_zero.mp
  apply rawTensorWordDerivation_zero X M 1 F F
    (δ 0 1 F - I.comp F (add_zero 1)) hdefect
  · rw [Cochain.comp_sub, hδunit, hIFunit, sub_self]
  · rw [Cochain.comp_sub, hgen, sub_self]

end CochainComplex
