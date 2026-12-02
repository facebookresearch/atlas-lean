/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.ModQuotient
import Mathlib.Data.ZMod.Basic

/-!
# A nonzero degree-zero class under quotient-homology comparison

For the actual integer differential ×2, the class of one in H₀ is nonzero. Reducing the
complex modulo six gives another independently projected class of one. A coefficient
functional to ZMod 2 annihilates the incoming differential and detects this target class.

The canonical comparison sends that target class to the quotient of the original H₀
class. Its coordinate equation uses native mapped left-homology data and cokernel projections;
neither class is chosen by applying an inverse of the homology comparison.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AddCommGrpCat

namespace MathlibExtTest.ModQuotientHomology

private abbrev V : AddCommGrpCat := AddCommGrpCat.of ℤ
private abbrev multiplyTwo : V ⟶ V :=
  AddCommGrpCat.ofHom ((2 : ℤ) • (AddMonoidHom.id ℤ))

private abbrev K : ChainComplex AddCommGrpCat ℕ :=
  ChainComplex.of (fun _ => V) (fun n => if n = 0 then multiplyTwo else 0) (by
    intro n
    simp)

private abbrev F := AddCommGrpCat.modQuotientFunctor 6
private abbrev L := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K
private abbrev S := K.sc 0

private lemma source_zero : K.d 0 0 = 0 := K.shape 0 0 (by decide)
private lemma target_zero : L.d 0 0 = 0 := L.shape 0 0 (by decide)
private lemma sc_zero : S.g = 0 := by
  change K.d 0 ((ComplexShape.down ℕ).next 0) = 0
  rw [ChainComplex.next_nat_zero]
  exact source_zero

private instance : F.PreservesLeftHomologyOf S :=
  F.preservesLeftHomology_of_zero_g S sc_zero

private abbrev sourceData : S.LeftHomologyData :=
  ShortComplex.LeftHomologyData.ofIsColimitCokernelCofork S sc_zero
    (CokernelCofork.ofπ (cokernel.π S.f) (cokernel.condition S.f)) (cokernelIsCokernel S.f)
private abbrev mappedData : (S.map F).LeftHomologyData := sourceData.map F

private abbrev sourceCycleLift : V ⟶ K.cycles 0 :=
  K.liftCycles (𝟙 V) 0 ChainComplex.next_nat_zero
    (by simpa only [Category.id_comp] using source_zero)
private abbrev targetCycleLift : L.X 0 ⟶ L.cycles 0 :=
  L.liftCycles (𝟙 (L.X 0)) 0 ChainComplex.next_nat_zero
    (by simpa only [Category.id_comp] using target_zero)

private abbrev sourceProjection : V ⟶ K.homology 0 := sourceCycleLift ≫ K.homologyπ 0
private abbrev targetProjection : L.X 0 ⟶ L.homology 0 := targetCycleLift ≫ L.homologyπ 0

private abbrev sourceClass : K.homology 0 := sourceProjection.hom (1 : ℤ)
private abbrev quotientClass : F.obj (K.homology 0) :=
  AddCommGrpCat.modQuotientMk (K.homology 0) 6 sourceClass
private abbrev targetOne : L.X 0 := AddCommGrpCat.modQuotientMk V 6 (1 : ℤ)
private abbrev targetClass : L.homology 0 := targetProjection.hom targetOne

private abbrev comparison : L.homology 0 ≅ F.obj (K.homology 0) :=
  K.modQuotientHomologyZeroIso 6

private lemma source_cycles_model : sourceData.cyclesIso.hom = K.iCycles 0 := by
  have h := sourceData.cyclesIso_hom_comp_i
  change sourceData.cyclesIso.hom ≫ (𝟙 V) = K.iCycles 0 at h
  simpa only [Category.comp_id] using! h

private lemma mapped_cycles_model : mappedData.cyclesIso.hom = L.iCycles 0 := by
  have h := mappedData.cyclesIso_hom_comp_i
  change mappedData.cyclesIso.hom ≫ F.map (𝟙 V) = L.iCycles 0 at h
  erw [CategoryTheory.Functor.map_id, Category.comp_id] at h
  exact h

private lemma source_lift_i : sourceCycleLift ≫ K.iCycles 0 = 𝟙 V :=
  K.liftCycles_i (𝟙 V) 0 ChainComplex.next_nat_zero _
private lemma target_lift_i : targetCycleLift ≫ L.iCycles 0 = 𝟙 (L.X 0) :=
  L.liftCycles_i (𝟙 (L.X 0)) 0 ChainComplex.next_nat_zero _

private lemma source_model_projection :
    sourceProjection ≫ sourceData.homologyIso.hom = cokernel.π S.f := by
  dsimp only [sourceProjection]
  erw [Category.assoc, sourceData.homologyπ_comp_homologyIso_hom]
  change sourceCycleLift ≫ sourceData.cyclesIso.hom ≫ cokernel.π S.f = cokernel.π S.f
  erw [source_cycles_model, ← Category.assoc, source_lift_i, Category.id_comp]

private lemma mapped_model_projection :
    targetProjection ≫ mappedData.homologyIso.hom = F.map (cokernel.π S.f) := by
  dsimp only [targetProjection]
  erw [Category.assoc, mappedData.homologyπ_comp_homologyIso_hom]
  change targetCycleLift ≫ mappedData.cyclesIso.hom ≫ F.map (cokernel.π S.f) =
    F.map (cokernel.π S.f)
  erw [mapped_cycles_model, ← Category.assoc, target_lift_i, Category.id_comp]

private lemma source_model_inverse_projection :
    cokernel.π S.f ≫ sourceData.homologyIso.inv = sourceProjection := by
  apply (cancel_mono sourceData.homologyIso.hom).1
  erw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact source_model_projection.symm

private lemma comparison_model : comparison =
    mappedData.homologyIso ≪≫ F.mapIso sourceData.homologyIso.symm := by
  change S.mapHomologyIso F = _
  exact sourceData.mapHomologyIso_eq F

private lemma comparison_projection : targetProjection ≫ comparison.hom =
    F.map sourceProjection := by
  erw [comparison_model]
  change targetProjection ≫
    (mappedData.homologyIso.hom ≫ F.map sourceData.homologyIso.inv) = F.map sourceProjection
  erw [← Category.assoc, mapped_model_projection, ← CategoryTheory.Functor.map_comp,
    source_model_inverse_projection]

private lemma comparison_class : comparison.hom.hom targetClass = quotientClass := by
  have h := congrArg
    (fun f : L.X 0 ⟶ F.obj (K.homology 0) => f.hom targetOne) comparison_projection
  change comparison.hom.hom targetClass = (F.map sourceProjection).hom targetOne at h
  exact h.trans (AddCommGrpCat.modQuotientMap_mk sourceProjection 6 (1 : ℤ))

private abbrev reduceRing : ZMod 6 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 6) _
private instance : Module (ZMod 6) (ZMod 2) := Module.compHom (ZMod 2) reduceRing
private abbrev T : ModuleCat (ZMod 6) := ModuleCat.of (ZMod 6) (ZMod 2)

private abbrev castDetector : V ⟶ (forget₂ (ModuleCat (ZMod 6)) AddCommGrpCat).obj T :=
  AddCommGrpCat.ofHom (Int.castRingHom (ZMod 2)).toAddMonoidHom
private abbrev termDetector : L.X 0 ⟶ T := AddCommGrpCat.modQuotientDesc 6 castDetector
private abbrev cycleDetector : L.cycles 0 ⟶ T := L.iCycles 0 ≫ termDetector

private lemma detector_boundary_zero : L.toCycles 1 0 ≫ cycleDetector = 0 := by
  dsimp only [cycleDetector]
  erw [← Category.assoc, HomologicalComplex.toCycles_i]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro q
  obtain ⟨m, rfl⟩ := (LinearMap.range (LinearMap.lsmul ℤ V (6 : ℤ))).mkQ_surjective q
  change termDetector.hom
    (AddCommGrpCat.modQuotientMap (K.d 1 0) 6 (AddCommGrpCat.modQuotientMk V 6 m)) = 0
  erw [AddCommGrpCat.modQuotientMap_mk]
  change (AddCommGrpCat.modQuotientDesc 6 castDetector).hom
    (AddCommGrpCat.modQuotientMk V 6 ((K.d 1 0).hom m)) = 0
  erw [AddCommGrpCat.modQuotientDesc_mk]
  have hm : (K.d 1 0).hom m = 2 * m := by
    change (ChainComplex.of.d (fun _ : ℕ => V)
      (fun n => if n = 0 then multiplyTwo else 0) (0 + 1) 0).hom m = 2 * m
    erw [ChainComplex.of_d]
    change (2 : ℤ) • m = 2 * m
    erw [zsmul_eq_mul, Int.cast_ofNat]
  erw [hm]
  change (Int.castRingHom (ZMod 2)) (2 * m) = 0
  erw [map_mul]
  have htwo : (Int.castRingHom (ZMod 2)) (2 : ℤ) = 0 := by decide
  erw [htwo, zero_mul]

private abbrev detector : L.homology 0 ⟶ T :=
  (L.homologyIsCokernel (i := 1) (j := 0) (ChainComplex.prev ℕ 0)).desc
    (CokernelCofork.ofπ cycleDetector detector_boundary_zero)

private lemma detector_projection : L.homologyπ 0 ≫ detector = cycleDetector :=
  (L.homologyIsCokernel (i := 1) (j := 0) (ChainComplex.prev ℕ 0)).fac
    (CokernelCofork.ofπ cycleDetector detector_boundary_zero) WalkingParallelPair.one

private lemma detector_class : detector.hom targetClass = (1 : ZMod 2) := by
  have h : targetProjection ≫ detector = termDetector := by
    dsimp only [targetProjection]
    rw [Category.assoc, detector_projection]
    dsimp only [cycleDetector]
    rw [← Category.assoc, target_lift_i, Category.id_comp]
  have hv := congrArg (fun f : L.X 0 ⟶ T => f.hom targetOne) h
  change detector.hom targetClass = termDetector.hom targetOne at hv
  exact hv.trans (AddCommGrpCat.modQuotientDesc_mk 6 castDetector (1 : ℤ))

private lemma targetClass_ne_zero : targetClass ≠ 0 := by
  intro h
  have hz : detector.hom targetClass = 0 := by rw [h, map_zero]
  exact (by decide : (1 : ZMod 2) ≠ 0) (detector_class.symm.trans hz)

private lemma quotientClass_ne_zero : quotientClass ≠ 0 := by
  intro h
  apply targetClass_ne_zero
  have hE := congrArg
    (fun f : L.homology 0 ⟶ L.homology 0 => f.hom targetClass) comparison.hom_inv_id
  have hz := congrArg comparison.inv.hom (comparison_class.trans h)
  rw [map_zero] at hz
  exact hE.symm.trans hz

private lemma sourceClass_ne_zero : sourceClass ≠ 0 := by
  intro h
  apply quotientClass_ne_zero
  change AddCommGrpCat.modQuotientMk (K.homology 0) 6 sourceClass = 0
  rw [h, map_zero]

private lemma K_d_one_zero : K.d 1 0 = multiplyTwo := by
  change ChainComplex.of.d (fun _ : ℕ => V)
    (fun n => if n = 0 then multiplyTwo else 0) (0 + 1) 0 = multiplyTwo
  rw [ChainComplex.of_d]
  rfl

example : (K.d 1 0).hom (1 : ℤ) = (2 : ℤ) := by
  rw [K_d_one_zero]
  rfl

example : sourceClass ≠ 0 ∧ targetClass ≠ 0 ∧ quotientClass ≠ 0 :=
  ⟨sourceClass_ne_zero, targetClass_ne_zero, quotientClass_ne_zero⟩

example : comparison.hom.hom targetClass = quotientClass := comparison_class

example : detector.hom targetClass = (1 : ZMod 2) := detector_class

example : comparison.inv.hom quotientClass = targetClass := by
  rw [← comparison_class]
  exact congrArg
    (fun f : L.homology 0 ⟶ L.homology 0 => f.hom targetClass) comparison.hom_inv_id

end MathlibExtTest.ModQuotientHomology
