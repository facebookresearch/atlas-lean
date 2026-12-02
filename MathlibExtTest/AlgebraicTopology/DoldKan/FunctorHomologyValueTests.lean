/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.AlgebraicTopology.DoldKan.FunctorHomology
import MathlibExt.AlgebraicTopology.DoldKan.QuasiIso
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Tactic.NormNum

/-!
# Projected homology classes under additive Moore transport

The constant simplicial integer module is normalized and transported to carrier universe one
by the native `ModuleCat.uliftFunctor`. Source and target degree-zero classes are formed from
Moore projection, cycle lifting and the native homology projection, before the comparison is
used. Their independent detectors read the original integers.

The additive Dold–Kan comparison takes the class of one to the class of one. Multiplication
by two gives two on both homology routes. The negative identity map supplies an
actual quasi-isomorphism for the homology-preservation application.
-/

noncomputable section

open CategoryTheory Limits AlgebraicTopology AlgebraicTopology.DoldKan Opposite
open CategoryTheory.Functor
open scoped Simplicial

namespace FunctorHomologyValueTests

universe u v

section ProjectedClasses

variable {E : Type u} [Category.{v} E] [HasZeroMorphisms E]

private def projectedClass (S : ShortComplex E) [S.HasHomology]
    (hg : S.g = 0) {A : E} (k : A ⟶ S.X₂) : A ⟶ S.homology :=
  S.liftCycles k (by rw [hg, comp_zero]) ≫ S.homologyπ

private lemma projectedClass_detector (S : ShortComplex E) [S.HasHomology]
    (hf : S.f = 0) (hg : S.g = 0) {A : E} (k : A ⟶ S.X₂) :
    projectedClass S hg k ≫
      (ShortComplex.LeftHomologyData.ofZeros S hf hg).homologyIso.hom = k := by
  let d := ShortComplex.LeftHomologyData.ofZeros S hf hg
  dsimp only [projectedClass]
  rw [Category.assoc, d.homologyπ_comp_homologyIso_hom, ← Category.assoc,
    d.liftCycles_comp_cyclesIso_hom]
  have h := d.liftK_i k (by rw [hg, comp_zero])
  change d.liftK k (by rw [hg, comp_zero]) ≫ 𝟙 S.X₂ = k at h
  change d.liftK k (by rw [hg, comp_zero]) ≫ 𝟙 S.X₂ = k
  exact h

private lemma projectedClass_naturality {S T : ShortComplex E}
    [S.HasHomology] [T.HasHomology] (hg : S.g = 0) (ht : T.g = 0)
    (f : S ⟶ T) {A : E} (k : A ⟶ S.X₂) :
    projectedClass S hg k ≫ ShortComplex.homologyMap f =
      projectedClass T ht (k ≫ f.τ₂) := by
  dsimp only [projectedClass]
  rw [Category.assoc, ShortComplex.homologyπ_naturality, ← Category.assoc,
    ShortComplex.liftCycles_comp_cyclesMap]

private lemma comp_projectedClass (S : ShortComplex E) [S.HasHomology]
    (hg : S.g = 0) {A B : E} (a : A ⟶ B) (k : B ⟶ S.X₂) :
    a ≫ projectedClass S hg k = projectedClass S hg (a ≫ k) := by
  dsimp only [projectedClass]
  rw [← Category.assoc, ShortComplex.comp_liftCycles]

end ProjectedClasses

private abbrev C := ModuleCat.{0} ℤ
private abbrev D := ModuleCat.{1} ℤ
private abbrev A : C := ModuleCat.of ℤ ℤ
private abbrev F : C ⥤ D := ModuleCat.uliftFunctor.{1, 0} ℤ
private abbrev X : SimplicialObject C := (SimplicialObject.const C).obj A
private abbrev Y : SimplicialObject D := X ⋙ F
private abbrev NX := (normalizedMooreComplex C).obj X
private abbrev NY := (normalizedMooreComplex D).obj Y
private abbrev MX := (mappedNormalizedFunctor F).obj X
private abbrev SX := MX.sc 0
private abbrev SY := NY.sc 0
private abbrev raw : D := F.obj A

private lemma projection_inclusion_zero {E : Type u} [Category.{v} E] [Abelian E]
    (Z : SimplicialObject E) :
    (PInftyToNormalizedMooreComplex Z).f 0 ≫ (inclusionOfMooreComplexMap Z).f 0 =
      𝟙 (Z.obj (op ⦋0⦌)) := by
  let p := PInftyToNormalizedMooreComplex Z
  let i := inclusionOfMooreComplexMap Z
  have hc := congrArg
    (fun f : (alternatingFaceMapComplex E).obj Z ⟶
      (alternatingFaceMapComplex E).obj Z => f.f 0)
    (PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap Z)
  exact (HomologicalComplex.comp_f p i 0).symm.trans (hc.trans PInfty_f_0)

private lemma inclusion_projection_zero {E : Type u} [Category.{v} E] [Abelian E]
    (Z : SimplicialObject E) :
    (inclusionOfMooreComplexMap Z).f 0 ≫ (PInftyToNormalizedMooreComplex Z).f 0 =
      𝟙 (((normalizedMooreComplex E).obj Z).X 0) := by
  let i := inclusionOfMooreComplexMap Z
  let p := PInftyToNormalizedMooreComplex Z
  have hi := (splitMonoInclusionOfMooreComplexMap Z).id
  change i ≫ p = 𝟙 ((normalizedMooreComplex E).obj Z) at hi
  have hc := congrArg
    (fun f : (normalizedMooreComplex E).obj Z ⟶
      (normalizedMooreComplex E).obj Z => f.f 0) hi
  exact (HomologicalComplex.comp_f i p 0).symm.trans
    (hc.trans (HomologicalComplex.id_f _ 0))

private lemma normalized_d_zero {E : Type u} [Category.{v} E] [Abelian E]
    (Z : SimplicialObject E)
    (hd : ((alternatingFaceMapComplex E).obj Z).d 1 0 = 0) :
    ((normalizedMooreComplex E).obj Z).d 1 0 = 0 := by
  let N : ChainComplex E ℕ := (normalizedMooreComplex E).obj Z
  let i : N.X 0 ⟶ ((alternatingFaceMapComplex E).obj Z).X 0 :=
    (inclusionOfMooreComplexMap Z).f 0
  let p := (PInftyToNormalizedMooreComplex Z).f 0
  have hi : i ≫ p = 𝟙 (N.X 0) := inclusion_projection_zero Z
  have hc : N.d 1 0 ≫ i = 0 := by
    rw [← (inclusionOfMooreComplexMap Z).comm 1 0, hd, comp_zero]
  have he : (N.d 1 0 ≫ i) ≫ p = N.d 1 0 :=
    (Category.assoc (N.d 1 0) i p).trans
      ((congrArg (fun f : N.X 0 ⟶ N.X 0 => N.d 1 0 ≫ f) hi).trans
        (Category.comp_id (N.d 1 0)))
  have hz : (N.d 1 0 ≫ i) ≫ p = 0 := by rw [hc, zero_comp]
  exact he.symm.trans hz

private lemma chain_sc_g_zero {E : Type u} [Category.{v} E] [Abelian E]
    (K : ChainComplex E ℕ) : (K.sc 0).g = 0 := by
  change K.d 0 ((ComplexShape.down ℕ).next 0) = 0
  exact K.shape 0 _ (by simp [ComplexShape.down_Rel])

private lemma chain_sc_f_zero {E : Type u} [Category.{v} E] [Abelian E]
    (K : ChainComplex E ℕ) (hd : K.d 1 0 = 0) : (K.sc 0).f = 0 := by
  change K.d ((ComplexShape.down ℕ).prev 0) 0 = 0
  by_cases h : (ComplexShape.down ℕ).prev 0 = 1
  · rw [h]
    exact hd
  · exact K.shape _ 0 (by simpa [ComplexShape.down_Rel, eq_comm] using h)

private lemma NX_d_zero : NX.d 1 0 = 0 := by
  apply normalized_d_zero X
  rw [alternatingFaceMapComplex_obj_d]
  change (∑ i : Fin 2, (-1 : ℤ) ^ i.val • X.δ i) = 0
  let f : Fin 2 → (A ⟶ A) := fun i => (-1 : ℤ) ^ i.val • X.δ i
  have h0 : f 0 = 𝟙 A := by
    change (1 : ℤ) • X.δ (0 : Fin 2) = 𝟙 A
    exact (one_smul ℤ (X.δ (0 : Fin 2))).trans (rfl : X.δ (0 : Fin 2) = 𝟙 A)
  have h1 : f 1 = -𝟙 A := by
    change (-1 : ℤ) • X.δ (1 : Fin 2) = -𝟙 A
    exact (neg_one_smul ℤ (X.δ (1 : Fin 2))).trans
      (congrArg (fun m : A ⟶ A => -m) (rfl : X.δ (1 : Fin 2) = 𝟙 A))
  exact (Fin.sum_univ_two f).trans
    ((congrArg₂ (fun a b : A ⟶ A => a + b) h0 h1).trans (add_neg_cancel (𝟙 A)))

private lemma NY_d_zero : NY.d 1 0 = 0 := by
  apply normalized_d_zero Y
  have hδ : ∀ i : Fin 2, Y.δ i = 𝟙 raw := by
    intro i
    change F.map (X.δ i) = 𝟙 raw
    exact (congrArg (fun m : A ⟶ A => F.map m) (rfl : X.δ i = 𝟙 A)).trans (F.map_id A)
  rw [alternatingFaceMapComplex_obj_d]
  change (∑ i : Fin 2, (-1 : ℤ) ^ i.val • Y.δ i) = 0
  let f : Fin 2 → (raw ⟶ raw) := fun i => (-1 : ℤ) ^ i.val • Y.δ i
  have h0 : f 0 = 𝟙 raw := by
    change (1 : ℤ) • Y.δ (0 : Fin 2) = 𝟙 raw
    simpa only [one_smul] using hδ 0
  have h1 : f 1 = -𝟙 raw := by
    change (-1 : ℤ) • Y.δ (1 : Fin 2) = -𝟙 raw
    exact (neg_one_smul ℤ (Y.δ (1 : Fin 2))).trans
      (congrArg (fun m : raw ⟶ raw => -m) (hδ 1))
  exact (Fin.sum_univ_two f).trans
    ((congrArg₂ (fun a b : raw ⟶ raw => a + b) h0 h1).trans (add_neg_cancel (𝟙 raw)))

private lemma MX_d_zero : MX.d 1 0 = 0 := by
  change F.map (NX.d 1 0) = 0
  rw [NX_d_zero, Functor.map_zero]

private lemma SX_f : SX.f = 0 := chain_sc_f_zero MX MX_d_zero
private lemma SX_g : SX.g = 0 := chain_sc_g_zero MX
private lemma SY_f : SY.f = 0 := chain_sc_f_zero NY NY_d_zero
private lemma SY_g : SY.g = 0 := chain_sc_g_zero NY

private abbrev sourcePointMap : raw ⟶ MX.X 0 := F.map ((PInftyToNormalizedMooreComplex X).f 0)
private abbrev targetPointMap : raw ⟶ NY.X 0 := (PInftyToNormalizedMooreComplex Y).f 0
private abbrev sourceClassMap : raw ⟶ MX.homology 0 := projectedClass SX SX_g sourcePointMap
private abbrev targetClassMap : raw ⟶ NY.homology 0 := projectedClass SY SY_g targetPointMap

private abbrev sourceDetector : MX.homology 0 ⟶ raw :=
  (ShortComplex.LeftHomologyData.ofZeros SX SX_f SX_g).homologyIso.hom ≫
    F.map ((inclusionOfMooreComplexMap X).f 0)

private abbrev targetDetector : NY.homology 0 ⟶ raw :=
  (ShortComplex.LeftHomologyData.ofZeros SY SY_f SY_g).homologyIso.hom ≫
    (inclusionOfMooreComplexMap Y).f 0

private lemma mapped_projection_inclusion_zero :
    sourcePointMap ≫ F.map ((inclusionOfMooreComplexMap X).f 0) = 𝟙 raw := by
  let p : A ⟶ NX.X 0 := (PInftyToNormalizedMooreComplex X).f 0
  let i : NX.X 0 ⟶ A := (inclusionOfMooreComplexMap X).f 0
  have h : p ≫ i = 𝟙 A := projection_inclusion_zero X
  exact (F.map_comp p i).symm.trans
    ((congrArg (fun f : A ⟶ A => F.map f) h).trans (F.map_id A))

private lemma source_class_detector : sourceClassMap ≫ sourceDetector = 𝟙 raw := by
  rw [← Category.assoc, projectedClass_detector]
  exact mapped_projection_inclusion_zero

private lemma target_class_detector : targetClassMap ≫ targetDetector = 𝟙 raw := by
  rw [← Category.assoc, projectedClass_detector]
  exact projection_inclusion_zero Y

private abbrev sourceClass (z : ℤ) : MX.homology 0 := sourceClassMap.hom (ULift.up z)
private abbrev targetClass (z : ℤ) : NY.homology 0 := targetClassMap.hom (ULift.up z)
private abbrev comparison := mappedNormalizedHomotopyEquiv F X
private abbrev χ := comparison.toHomologyIso 0

private lemma comparison_point_map : sourcePointMap ≫ comparison.hom.f 0 = targetPointMap := by
  let i : MX.X 0 ⟶ raw := F.map ((inclusionOfMooreComplexMap X).f 0)
  have hhom : comparison.hom.f 0 = i ≫ targetPointMap := by
    change i ≫ (𝟙 raw ≫ targetPointMap) = i ≫ targetPointMap
    exact congrArg (fun f : raw ⟶ NY.X 0 => i ≫ f) (Category.id_comp targetPointMap)
  have hi : sourcePointMap ≫ i = 𝟙 raw := mapped_projection_inclusion_zero
  exact (congrArg (fun f : MX.X 0 ⟶ NY.X 0 => sourcePointMap ≫ f) hhom).trans
    ((Category.assoc sourcePointMap i targetPointMap).symm.trans
      ((congrArg (fun f : raw ⟶ raw => f ≫ targetPointMap) hi).trans
        (Category.id_comp targetPointMap)))

private lemma comparison_class_map : sourceClassMap ≫ χ.hom = targetClassMap := by
  change projectedClass SX SX_g sourcePointMap ≫
      ShortComplex.homologyMap
        ((HomologicalComplex.shortComplexFunctor D (ComplexShape.down ℕ) 0).map
          comparison.hom) = projectedClass SY SY_g targetPointMap
  rw [projectedClass_naturality]
  change projectedClass SY SY_g (sourcePointMap ≫ comparison.hom.f 0) = _
  rw [comparison_point_map]

private lemma source_detector_value (z : ℤ) : sourceDetector.hom (sourceClass z) = ULift.up z := by
  have h := congrArg (fun f : raw ⟶ raw => f.hom (ULift.up z)) source_class_detector
  change sourceDetector.hom (sourceClass z) = ULift.up z at h
  exact h

private lemma target_detector_value (z : ℤ) : targetDetector.hom (targetClass z) = ULift.up z := by
  have h := congrArg (fun f : raw ⟶ raw => f.hom (ULift.up z)) target_class_detector
  change targetDetector.hom (targetClass z) = ULift.up z at h
  exact h

private lemma comparison_value (z : ℤ) : χ.hom.hom (sourceClass z) = targetClass z := by
  have h := congrArg (fun f : raw ⟶ NY.homology 0 => f.hom (ULift.up z)) comparison_class_map
  change χ.hom.hom (sourceClass z) = targetClass z at h
  exact h

private abbrev scalar (z : ℤ) : A ⟶ A := ModuleCat.ofHom (z • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
private abbrev φ (z : ℤ) : X ⟶ X := (SimplicialObject.const C).map (scalar z)
private abbrev sourceCoefficient (z : ℤ) := (mappedNormalizedFunctor F).map (φ z)
private abbrev targetCoefficient (z : ℤ) := (whiskeredNormalizedFunctor F).map (φ z)

private lemma source_coefficient_point (z : ℤ) :
    sourcePointMap ≫ (sourceCoefficient z).f 0 = F.map (scalar z) ≫ sourcePointMap := by
  let p : A ⟶ NX.X 0 := (PInftyToNormalizedMooreComplex X).f 0
  let f : NX.X 0 ⟶ NX.X 0 := ((normalizedMooreComplex C).map (φ z)).f 0
  have h := congrArg (fun m : (alternatingFaceMapComplex C).obj X ⟶ NX => m.f 0)
    (PInftyToNormalizedMooreComplex_naturality (φ z))
  change scalar z ≫ p = p ≫ f at h
  exact (F.map_comp p f).symm.trans
    ((congrArg (fun m : A ⟶ NX.X 0 => F.map m) h.symm).trans
      (F.map_comp (scalar z) p))

private lemma target_coefficient_point (z : ℤ) :
    targetPointMap ≫ (targetCoefficient z).f 0 = F.map (scalar z) ≫ targetPointMap := by
  have h := congrArg (fun f : (alternatingFaceMapComplex D).obj Y ⟶ NY => f.f 0)
    (PInftyToNormalizedMooreComplex_naturality (whiskerRight (φ z) F))
  change F.map (scalar z) ≫ targetPointMap = targetPointMap ≫ (targetCoefficient z).f 0 at h
  exact h.symm

private lemma source_coefficient_class (z : ℤ) :
    sourceClassMap ≫ HomologicalComplex.homologyMap (sourceCoefficient z) 0 =
      F.map (scalar z) ≫ sourceClassMap := by
  change projectedClass SX SX_g sourcePointMap ≫
      ShortComplex.homologyMap
        ((HomologicalComplex.shortComplexFunctor D (ComplexShape.down ℕ) 0).map
          (sourceCoefficient z)) = F.map (scalar z) ≫ projectedClass SX SX_g sourcePointMap
  rw [projectedClass_naturality]
  change projectedClass SX SX_g (sourcePointMap ≫ (sourceCoefficient z).f 0) = _
  rw [source_coefficient_point, ← comp_projectedClass]

private lemma mapped_scalar_value (z w : ℤ) :
    (F.map (scalar z)).hom (ULift.up w) = ULift.up (z * w) := by
  change ULift.up ((z : ℤ) • w) = ULift.up (z * w)
  simp only [smul_eq_mul]

private lemma source_coefficient_value (z w : ℤ) :
    (HomologicalComplex.homologyMap (sourceCoefficient z) 0).hom (sourceClass w) =
      sourceClass (z * w) := by
  have h := congrArg (fun f : raw ⟶ MX.homology 0 => f.hom (ULift.up w))
    (source_coefficient_class z)
  change (HomologicalComplex.homologyMap (sourceCoefficient z) 0).hom (sourceClass w) =
    sourceClassMap.hom ((F.map (scalar z)).hom (ULift.up w)) at h
  exact h.trans (congrArg sourceClassMap.hom (mapped_scalar_value z w))

example : sourceDetector.hom (sourceClass 1) = ULift.up 1 := source_detector_value 1

example : targetDetector.hom (targetClass 1) = ULift.up 1 := target_detector_value 1

example : sourceClass 1 ≠ 0 := by
  intro h
  have hv := source_detector_value 1
  rw [h, map_zero] at hv
  have hi : (0 : ℤ) = 1 := congrArg ULift.down hv
  exact zero_ne_one hi

example : targetClass 1 ≠ 0 := by
  intro h
  have hv := target_detector_value 1
  rw [h, map_zero] at hv
  have hi : (0 : ℤ) = 1 := congrArg ULift.down hv
  exact zero_ne_one hi

example : χ.hom.hom (sourceClass 1) = targetClass 1 := comparison_value 1

example : targetDetector.hom (χ.hom.hom (sourceClass 2)) = ULift.up 2 := by
  rw [comparison_value, target_detector_value]

example : ((mappedNormalizedHomologyNatIso F 0).hom.app X).hom (sourceClass 1) =
    targetClass 1 := by
  change (((mappedNormalizedHomologyNatIso F 0).app X).hom).hom (sourceClass 1) = _
  rw [mappedNormalizedHomologyNatIso_app]
  exact comparison_value 1

example : (HomologicalComplex.homologyMap (sourceCoefficient 2) 0).hom (sourceClass 1) =
    sourceClass 2 := by
  simpa using source_coefficient_value 2 1

example : targetDetector.hom
    (χ.hom.hom ((HomologicalComplex.homologyMap (sourceCoefficient 2) 0).hom
      (sourceClass 1))) = ULift.up 2 := by
  rw [source_coefficient_value, comparison_value, target_detector_value]
  rfl

example : targetDetector.hom
    ((HomologicalComplex.homologyMap (targetCoefficient 2) 0).hom
      (χ.hom.hom (sourceClass 1))) = ULift.up 2 := by
  have h := mappedNormalizedHomology_naturality F (φ 2) 0
  have hv := ConcreteCategory.congr_hom h (sourceClass 1)
  change χ.hom.hom ((HomologicalComplex.homologyMap (sourceCoefficient 2) 0).hom
      (sourceClass 1)) =
    (HomologicalComplex.homologyMap (targetCoefficient 2) 0).hom
      (χ.hom.hom (sourceClass 1)) at hv
  rw [← hv, source_coefficient_value,
    comparison_value, target_detector_value]
  rfl

example : Projective (NX.X 0) := by
  let _ : Projective (X.obj (op ⦋0⦌)) := by
    change Projective A
    exact ModuleCat.projective_of_free (Module.Basis.singleton Unit ℤ)
  exact SimplicialObject.normalizedDegree_projective_of_projective X 0

private def negA : A ≅ A where
  hom := -𝟙 A
  inv := -𝟙 A
  hom_inv_id := by simp
  inv_hom_id := by simp

private abbrev negX := (SimplicialObject.const C).mapIso negA

example : QuasiIso ((normalizedMooreComplex D).map (whiskerRight negX.hom F)) := by
  let _ : F.PreservesHomology := by infer_instance
  exact quasiIso_normalizedMap_of_quasiIso_of_preservesHomology F negX.hom (by infer_instance)

end FunctorHomologyValueTests
