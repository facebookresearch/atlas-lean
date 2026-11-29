/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import
  MathlibExt.Algebra.Homology.Hochschild.NonUnital.ConnesComparisonWorkingHeightNaturality
public import MathlibExt.Algebra.Homology.Hochschild.NonUnital.SBI
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# A torsion-ground polynomial inclusion in the Connes and SBI squares

The ground ring is `ZMod 6`. The algebra map is the constant inclusion into its polynomial
ring, with evaluation at zero as an actual retraction. The cyclic degree-zero class comes
from the raw `(0,0)` unit tensor. A column-zero augmentation detects it as `1` before any
working-height comparison is used. Its polynomial image is independently detected by
evaluation at zero. The comparison is tested at extra height one; no rational comparison
isomorphism is available or assumed. The retained-column SBI class is formed by the actual
cell inclusion, and its image under `I₀` is the same nonzero cyclic class.
-/

noncomputable section

open CategoryTheory Limits HomologicalComplex HomologicalComplex₂
open ModuleCat.Algebra.Hochschild ModuleCat.Algebra.Hochschild.NonUnital
open scoped TensorProduct

namespace MathlibExtTest.ConnesSBINaturality

private abbrev k := ZMod 6
private abbrev polynomial := Polynomial k

private lemma k_zero_ne_one : (0 : k) ≠ 1 := by decide

private def inclusion : k →ₙₐ[k] polynomial :=
  (Algebra.ofId k polynomial).toNonUnitalAlgHom

private def evaluation : polynomial →ₙₐ[k] k :=
  (Polynomial.aeval (0 : k)).toNonUnitalAlgHom

private lemma evaluation_inclusion : evaluation.comp inclusion = NonUnitalAlgHom.id k k := by
  ext a
  change Polynomial.aeval (0 : k) (Polynomial.C a) = a
  exact Polynomial.aeval_C (0 : k) a

example : (Polynomial.X : polynomial) ∉ Set.range inclusion := by
  rintro ⟨a, ha⟩
  have h := congrArg (fun p : polynomial => p.coeff 1) ha
  change (Polynomial.C a).coeff 1 = Polynomial.X.coeff 1 at h
  simp only [Polynomial.coeff_C, if_neg (by decide : (1 : ℕ) ≠ 0),
    Polynomial.coeff_X_one] at h
  exact k_zero_ne_one h

section RawClass

variable (A : Type) [CommRing A] [Algebra k A]

private abbrev N := ModuleCat.of k A
private abbrev K := cyclicTotal k A
private abbrev S := (ChainComplex.single₀ (ModuleCat k)).obj (N A)

private def emptyWord (a : A) : NonUnital.chainLevel k A A 0 :=
  a ⊗ₜ[k] PiTensorProduct.tprod k (fun i : Fin 0 => Fin.elim0 i)

private def decode : NonUnital.chainLevel k A A 0 ≃ₗ[k] A :=
  (TensorProduct.congr (LinearEquiv.refl k A)
    (PiTensorProduct.isEmptyEquiv (R := k) (s := fun _ : Fin 0 => A) (Fin 0))).trans
      (TensorProduct.rid k A)

private lemma decode_emptyWord (a : A) : decode A (emptyWord A a) = a := by
  simp only [decode, emptyWord, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, PiTensorProduct.isEmptyEquiv_apply_tprod,
    TensorProduct.rid_tmul, one_smul]

private lemma decode_symm (a : A) : (decode A).symm a = emptyWord A a := by
  exact (decode A).injective
    (((decode A).apply_symm_apply a).trans (decode_emptyWord A a).symm)

private lemma b_one_zero : (bComplex k A).d 1 0 = 0 := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro m t
  let F : TensorPower k 1 A →ₗ[k] NonUnital.chainLevel k A A 0 :=
    ((bComplex k A).d 1 0).hom.comp (TensorProduct.mk k A (TensorPower k 1 A) m)
  have hf : F = 0 := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro a
    change ((bComplex k A).d 1 0).hom (m ⊗ₜ[k] PiTensorProduct.tprod k a) = 0
    have hd := bComplex_d k A 0
    simp only [Fin.sum_univ_two, pow_zero, pow_one, one_zsmul, neg_one_zsmul] at hd
    have h := ConcreteCategory.congr_hom hd (m ⊗ₜ[k] PiTensorProduct.tprod k a)
    change ((bComplex k A).d 1 0).hom (m ⊗ₜ[k] PiTensorProduct.tprod k a) =
      (regularFace k A 0 0).hom (m ⊗ₜ[k] PiTensorProduct.tprod k a) -
        (regularFace k A 0 (Fin.last 1)).hom (m ⊗ₜ[k] PiTensorProduct.tprod k a) at h
    rw [regularFace_first_tprod, regularFace_last_tprod] at h
    have ha : hochschildDropFirst a = hochschildDropLast a := by
      funext i
      exact Fin.elim0 i
    simpa only [ha, mul_comm m (a 0), sub_self] using h
  exact DFunLike.congr_fun hf t

private lemma column_one_zero : ((cyclicBicomplex k A).X 0).d 1 0 = 0 := by
  let d : NonUnital.chainLevel k A A 1 ⟶ NonUnital.chainLevel k A A 0 :=
    (bComplex k A).d 1 0
  let d' : NonUnital.chainLevel k A A 1 ⟶ NonUnital.chainLevel k A A 0 :=
    (bPrimeComplex k A).d 1 0
  change (if Even (0 : ℕ) then d else d') = 0
  rw [if_pos (show Even (0 : ℕ) from ⟨0, rfl⟩)]
  exact b_one_zero A

private lemma horizontal_zero : ((cyclicBicomplex k A).d 1 0).f 0 = 0 := by
  let V := NonUnital.chainLevel k A A 0
  apply ModuleCat.hom_ext
  exact (NonUnital.connesComplex_levelMap k A 0).trans
    ((congrArg (fun t : Module.End k V => 1 - t)
      (TensorPower.consCyclicOperator_zero k A)).trans
        (sub_self (1 : Module.End k V)))

private def columnAugmentation : (cyclicBicomplex k A).X 0 ⟶ S A :=
  (ChainComplex.toSingle₀Equiv _ (N A)).symm
    ⟨ModuleCat.ofHom (decode A).toLinearMap, by
      rw [column_one_zero, Limits.zero_comp]⟩

private lemma horizontal_augmentation_zero :
    (cyclicBicomplex k A).d 1 0 ≫ columnAugmentation A = 0 := by
  apply (ChainComplex.toSingle₀Equiv _ (N A)).injective
  apply Subtype.ext
  change ((cyclicBicomplex k A).d 1 0).f 0 ≫ (columnAugmentation A).f 0 = 0
  rw [horizontal_zero, Limits.zero_comp]

private def connesAugmentation : connesComplex k A ⟶ S A :=
  cokernel.desc ((cyclicBicomplex k A).d 1 0) (columnAugmentation A)
    (horizontal_augmentation_zero A)

private def totalAugmentation : K A ⟶ S A :=
  cyclicToConnes k A ≫ connesAugmentation A

private def rawEmbedding : N A ⟶ (K A).X 0 :=
  ModuleCat.ofHom (decode A).symm.toLinearMap ≫
    (cyclicBicomplex k A).ιTotal (ComplexShape.down ℕ) 0 0 0 rfl

private def rawChain : S A ⟶ K A :=
  (ChainComplex.fromSingle₀Equiv (K A) (N A)).symm (rawEmbedding A)

private def sourceHomologyIso : (S A).homology 0 ≅ N A :=
  singleObjHomologySelfIso (ComplexShape.down ℕ) 0 (N A)

private lemma raw_augmentation : rawChain A ≫ totalAugmentation A = 𝟙 (S A) := by
  apply (ChainComplex.fromSingle₀Equiv (S A) (N A)).injective
  change (rawChain A).f 0 ≫ (totalAugmentation A).f 0 = 𝟙 (N A)
  have hRaw : (rawChain A).f 0 = rawEmbedding A :=
    ChainComplex.fromSingle₀Equiv_symm_apply_f_zero (rawEmbedding A)
  let f : NonUnital.chainLevel k A A 0 ⟶ N A := ModuleCat.ofHom (decode A).toLinearMap
  have hf : ((cyclicBicomplex k A).X 0).d 1 0 ≫ f = 0 := by
    rw [column_one_zero, Limits.zero_comp]
  have hCol : (columnAugmentation A).f 0 = f :=
    ChainComplex.toSingle₀Equiv_symm_apply_f_zero f hf
  have hπ : (cokernel.π ((cyclicBicomplex k A).d 1 0)).f 0 ≫
      (connesAugmentation A).f 0 = (columnAugmentation A).f 0 := by
    dsimp only [connesAugmentation]
    rw [← HomologicalComplex.comp_f, cokernel.π_desc]
  rw [hRaw]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change ((connesAugmentation A).f 0).hom
      (((cyclicToConnes k A).f 0).hom
        (((cyclicBicomplex k A).ιTotal (ComplexShape.down ℕ) 0 0 0 rfl).hom
          ((decode A).symm a))) = a
  have hi := ConcreteCategory.congr_hom (cyclicToConnes_ι_zero k A 0) ((decode A).symm a)
  have hp := ConcreteCategory.congr_hom hπ ((decode A).symm a)
  rw [hi, hp, hCol]
  change decode A ((decode A).symm a) = a
  exact (decode A).apply_symm_apply a

private def sourceUnit : (S A).homology 0 :=
  (sourceHomologyIso A).inv.hom (1 : A)

private def rawClass : cyclicHomology k A 0 :=
  (HomologicalComplex.homologyMap (rawChain A) 0).hom (sourceUnit A)

private def connesDetector : connesHomology k A 0 ⟶ N A :=
  HomologicalComplex.homologyMap (connesAugmentation A) 0 ≫
    (sourceHomologyIso A).hom

private def detector : cyclicHomology k A 0 ⟶ N A :=
  cyclicToConnesHomology k A 0 ≫ connesDetector A

private lemma rawClass_value : (detector A).hom (rawClass A) = (1 : A) := by
  have h : HomologicalComplex.homologyMap (rawChain A) 0 ≫
      HomologicalComplex.homologyMap (totalAugmentation A) 0 =
      𝟙 ((S A).homology 0) := by
    rw [← HomologicalComplex.homologyMap_comp, raw_augmentation,
      HomologicalComplex.homologyMap_id]
  let e : (S A).homology 0 ≅ N A := sourceHomologyIso A
  have hD : HomologicalComplex.homologyMap (rawChain A) 0 ≫ detector A = e.hom := by
    let f : (S A).homology 0 ⟶ (K A).homology 0 :=
      HomologicalComplex.homologyMap (rawChain A) 0
    let p : (K A).homology 0 ⟶ (connesComplex k A).homology 0 :=
      HomologicalComplex.homologyMap (cyclicToConnes k A) 0
    let q : (connesComplex k A).homology 0 ⟶ (S A).homology 0 :=
      HomologicalComplex.homologyMap (connesAugmentation A) 0
    let g : (K A).homology 0 ⟶ (S A).homology 0 :=
      HomologicalComplex.homologyMap (totalAugmentation A) 0
    have hg : g = p ≫ q :=
      HomologicalComplex.homologyMap_comp (cyclicToConnes k A) (connesAugmentation A) 0
    have hh : (f ≫ g) ≫ e.hom = e.hom :=
      (congrArg (fun m => m ≫ e.hom) h).trans (Category.id_comp e.hom)
    change f ≫ (p ≫ q ≫ e.hom) = e.hom
    exact (congrArg (fun m => f ≫ m) (Category.assoc p q e.hom).symm).trans
      (((Category.assoc f (p ≫ q) e.hom).symm).trans
        ((congrArg (fun m => (f ≫ m) ≫ e.hom) hg.symm).trans hh))
  have hp := congrArg (fun f : (S A).homology 0 ⟶ N A => f.hom (sourceUnit A)) hD
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hp
  exact hp.trans (ModuleCat.hom_inv_apply e (1 : A))

end RawClass

private lemma raw_class_nonzero : rawClass k ≠ 0 := by
  intro h
  have hv := rawClass_value k
  rw [h, map_zero] at hv
  exact k_zero_ne_one hv

example : rawClass k ≠ 0 := raw_class_nonzero

private lemma polynomial_class_value :
    (detector k).hom ((cyclicHomologyMap evaluation 0).hom
      ((cyclicHomologyMap inclusion 0).hom (rawClass k))) = (1 : k) := by
  have h : cyclicHomologyMap inclusion 0 ≫ cyclicHomologyMap evaluation 0 =
      𝟙 (cyclicHomology k k 0) := by
    rw [← cyclicHomologyMap_comp, evaluation_inclusion, cyclicHomologyMap_id]
  have hp := congrArg (fun f : cyclicHomology k k 0 ⟶ cyclicHomology k k 0 =>
    f.hom (rawClass k)) h
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
    LinearMap.id_apply] at hp
  rw [show (cyclicHomologyMap evaluation 0).hom
    ((cyclicHomologyMap inclusion 0).hom (rawClass k)) = rawClass k from hp]
  exact rawClass_value k

example : (cyclicHomologyMap inclusion 0).hom (rawClass k) ≠ 0 := by
  intro h
  have hv := polynomial_class_value
  rw [h, map_zero, map_zero] at hv
  exact k_zero_ne_one hv

private abbrev U := ModuleCat.uliftFunctor.{1,0} k

private def heightDetector (A : Type) [CommRing A] [Algebra k A] :
    connesHomologyAtHeight.{0,0,1} k A 0 ⟶ U.obj (N A) :=
  HomologicalComplex.homologyMap
      (connesComplexLiftIsoAtHeight.{0,0,1} k A).inv 0 ≫
    ((U.mapHomologicalComplexHomologyIso (ComplexShape.down ℕ) 0).app
      (connesComplex k A)).hom ≫ U.map (connesDetector A)

private lemma height_detector_projection (A : Type) [CommRing A] [Algebra k A] :
    cyclicToConnesHomologyAtHeight.{0,0,1} k A 0 ≫ heightDetector A =
      U.map (detector A) := by
  let : ∀ m, PreservesColimit
      (Discrete.functor ((cyclicBicomplex k A).toGradedObject.mapObjFun
        (fun pq : ℕ × ℕ => pq.1 + pq.2) m)) U := fun m => by
    let : Fintype ((fun pq : ℕ × ℕ => pq.1 + pq.2) ⁻¹' {m}) :=
      Fintype.ofFinset (Finset.antidiagonal m) (fun pq => by
        simp only [Finset.mem_antidiagonal, Set.mem_preimage, Set.mem_singleton_iff])
    infer_instance
  let eT := HomologicalComplex₂.functorTotalIso U (cyclicBicomplex k A)
  let eQ := connesComplexLiftIsoAtHeight.{0,0,1} k A
  let χT := (U.mapHomologicalComplexHomologyIso (ComplexShape.down ℕ) 0).app (K A)
  let χQ := (U.mapHomologicalComplexHomologyIso (ComplexShape.down ℕ) 0).app
    (connesComplex k A)
  let p := cyclicToConnes k A
  let pH := cyclicToConnesAtHeight.{0,0,1} k A
  let m := HomologicalComplex.homologyMap
    ((U.mapHomologicalComplex (ComplexShape.down ℕ)).map p) 0
  let ht := HomologicalComplex.homologyMap eT.hom 0
  let hp := HomologicalComplex.homologyMap pH 0
  let hq := HomologicalComplex.homologyMap eQ.hom 0
  let hqInv := HomologicalComplex.homologyMap eQ.inv 0
  have hSquare : m ≫ hq = ht ≫ hp := by
    have h := congrArg (fun f => HomologicalComplex.homologyMap f 0)
      (HomologicalComplex₂.firstColumnCokernelProjection_map U (cyclicBicomplex k A))
    simp only [HomologicalComplex.homologyMap_comp] at h
    exact h
  have hQ : hq ≫ hqInv = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, Iso.hom_inv_id,
      HomologicalComplex.homologyMap_id]
  have hQAssoc : hq ≫ hqInv ≫ χQ.hom = χQ.hom := by
    rw [← Category.assoc, hQ, Category.id_comp]
  have hProjection : ht ≫ hp ≫ hqInv ≫ χQ.hom = m ≫ χQ.hom := by
    have h := congrArg (fun f => f ≫ hqInv ≫ χQ.hom) hSquare
    simpa only [Category.assoc, hQAssoc] using h.symm
  have hχ : U.map (HomologicalComplex.homologyMap p 0) ≫ χQ.inv = χT.inv ≫ m :=
    (U.mapHomologicalComplexHomologyIso (ComplexShape.down ℕ) 0).inv.naturality p
  have hχPoint : χT.inv ≫ m ≫ χQ.hom =
      U.map (HomologicalComplex.homologyMap p 0) := by
    have h := congrArg (fun f => f ≫ χQ.hom) hχ
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h.symm
  have hLift : (cyclicHomologyLiftIso.{1} k A 0).hom = χT.inv ≫ ht := rfl
  change ((cyclicHomologyLiftIso.{1} k A 0).hom ≫ hp) ≫
      (hqInv ≫ χQ.hom ≫ U.map (connesDetector A)) =
      U.map (HomologicalComplex.homologyMap p 0 ≫ connesDetector A)
  rw [hLift]
  calc
    _ = (χT.inv ≫ (ht ≫ hp ≫ hqInv ≫ χQ.hom)) ≫ U.map (connesDetector A) := by
      rfl
    _ = (χT.inv ≫ (m ≫ χQ.hom)) ≫ U.map (connesDetector A) := by rw [hProjection]
    _ = U.map (HomologicalComplex.homologyMap p 0) ≫ U.map (connesDetector A) :=
      congrArg (fun f => f ≫ U.map (connesDetector A)) hχPoint
    _ = U.map (HomologicalComplex.homologyMap p 0 ≫ connesDetector A) :=
      (U.map_comp _ _).symm

private lemma height_value :
    (heightDetector k).hom
      ((cyclicToConnesHomologyAtHeight.{0,0,1} k k 0).hom
        (ULift.up (rawClass k))) = ULift.up (1 : k) := by
  have h := congrArg
    (fun f : U.obj (cyclicHomology k k 0) ⟶ U.obj (N k) =>
      f.hom (ULift.up (rawClass k))) (height_detector_projection k)
  change (heightDetector k).hom
    ((cyclicToConnesHomologyAtHeight.{0,0,1} k k 0).hom (ULift.up (rawClass k))) =
      ULift.up ((detector k).hom (rawClass k)) at h
  exact h.trans (congrArg ULift.up (rawClass_value k))

example : (cyclicToConnesHomologyAtHeight.{0,0,1} k k 0).hom
    (ULift.up (rawClass k)) ≠ 0 := by
  intro h
  have hv := height_value
  rw [h, map_zero] at hv
  have hz := congrArg ULift.down hv
  exact k_zero_ne_one hz

example :
    (cyclicToConnesHomologyAtHeight.{0,0,1} k polynomial 0).hom
        ((cyclicHomologyMapAtHeight.{0,0,0,1} inclusion 0).hom
          (ULift.up (rawClass k))) =
      (connesHomologyMapAtHeight.{0,0,0,1} k k inclusion 0).hom
        ((cyclicToConnesHomologyAtHeight.{0,0,1} k k 0).hom
          (ULift.up (rawClass k))) := by
  exact congrArg
    (fun f : U.obj (cyclicHomology k k 0) ⟶
      connesHomologyAtHeight.{0,0,1} k polynomial 0 => f.hom (ULift.up (rawClass k)))
    (cyclicToConnesHomologyAtHeight_naturality.{0,0,0,1} inclusion 0)

private abbrev KH := cyclicBicomplexAtHeight.{0,0,1} k k

example : ((cyclicToConnesAtHeight.{0,0,1} k k).f 1).hom
    ((HomologicalComplex₂.ιTotal KH (ComplexShape.down ℕ) 1 0 1 rfl).hom
      (ULift.up (emptyWord k 1))) = 0 := by
  have h : HomologicalComplex₂.ιTotal KH (ComplexShape.down ℕ) 1 0 1 rfl ≫
      (cyclicToConnesAtHeight.{0,0,1} k k).f 1 = 0 :=
    HomologicalComplex₂.ι_firstColumnCokernelProjectionX_succ KH 0 0 1 rfl
  exact congrArg (fun f : ((KH).X 1).X 0 ⟶
    (connesComplexAtHeight.{0,0,1} k k).X 1 =>
      f.hom (ULift.up (emptyWord k 1))) h

private def retainedEmbedding : N k ⟶ (cyclicFirstTwoColumns k k).X 0 :=
  ModuleCat.ofHom (decode k).symm.toLinearMap ≫
    cyclicFirstTwoColumnCell k k (0 : Fin 2) 0 0 rfl

private def retainedChain : S k ⟶ cyclicFirstTwoColumns k k :=
  (ChainComplex.fromSingle₀Equiv (cyclicFirstTwoColumns k k) (N k)).symm
    retainedEmbedding

private def retainedClass : cyclicRawHochschildHomology k k 0 :=
  (HomologicalComplex.homologyMap retainedChain 0).hom (sourceUnit k)

private lemma retained_inclusion :
    retainedChain ≫ (cyclicTwoColumnSequence k k).f = rawChain k := by
  apply (ChainComplex.fromSingle₀Equiv (K k) (N k)).injective
  change retainedChain.f 0 ≫ (cyclicTwoColumnSequence k k).f.f 0 = (rawChain k).f 0
  have hRetained : retainedChain.f 0 = retainedEmbedding :=
    ChainComplex.fromSingle₀Equiv_symm_apply_f_zero retainedEmbedding
  have hRaw : (rawChain k).f 0 = rawEmbedding k :=
    ChainComplex.fromSingle₀Equiv_symm_apply_f_zero (rawEmbedding k)
  rw [hRetained, hRaw]
  dsimp only [retainedEmbedding, rawEmbedding]
  rw [Category.assoc, cyclicFirstTwoColumnCell_inclusion]

private lemma retained_class_inclusion :
    (cyclicSBIInclusion k k 0).hom retainedClass = rawClass k := by
  have h : HomologicalComplex.homologyMap retainedChain 0 ≫ cyclicSBIInclusion k k 0 =
      HomologicalComplex.homologyMap (rawChain k) 0 := by
    have hi := cyclicSBIInclusion_eq_homologyMap k k 0
    have hc := HomologicalComplex.homologyMap_comp retainedChain (cyclicTwoColumnSequence k k).f 0
    have hr := congrArg
      (fun f : S k ⟶ K k => HomologicalComplex.homologyMap f 0) retained_inclusion
    exact (congrArg (fun f => HomologicalComplex.homologyMap retainedChain 0 ≫ f) hi).trans
      (hc.symm.trans hr)
  exact congrArg (fun f : (S k).homology 0 ⟶ cyclicHomology k k 0 =>
    f.hom (sourceUnit k)) h

example : (cyclicSBIInclusion k k 0).hom retainedClass ≠ 0 := by
  rw [retained_class_inclusion]
  exact raw_class_nonzero

example : (detector k).hom ((cyclicHomologyMap evaluation 0).hom
    ((cyclicSBIInclusion k polynomial 0).hom
      (((cyclicSBIDiagramMap inclusion).hMap 0).hom retainedClass))) = (1 : k) := by
  have h := congrArg
    (fun f : cyclicRawHochschildHomology k k 0 ⟶ cyclicHomology k polynomial 0 =>
      f.hom retainedClass) (cyclicSBIInclusion_naturality inclusion 0)
  change (cyclicSBIInclusion k polynomial 0).hom
      (((cyclicSBIDiagramMap inclusion).hMap 0).hom retainedClass) =
    (cyclicHomologyMap inclusion 0).hom ((cyclicSBIInclusion k k 0).hom retainedClass) at h
  rw [h, retained_class_inclusion]
  exact polynomial_class_value

example : ((cyclicTwoColumnSequence k k).g.f 0).hom
    (((cyclicBicomplex k k).ιTotal (ComplexShape.down ℕ) 0 0 0 rfl).hom
      (emptyWord k 1)) = 0 := by
  exact congrArg (fun f : NonUnital.chainLevel k k k 0 ⟶ (cyclicTwoColumnTail k k).X 0 =>
    f.hom (emptyWord k 1))
    (cyclicTwoColumnProjection_retained k k (0 : Fin 2) 0 0 rfl)

end MathlibExtTest.ConnesSBINaturality
