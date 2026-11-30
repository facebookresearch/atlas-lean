/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleGodementAcyclic
public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleInverseImageGerms
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Data.Real.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Defs
public meta import Mathlib.Tactic.NormNum

/-!
# Integer sections in the geometric Godement construction

Use the canonical separable-closure geometric point over the zero prime of `Spec ℝ`.
The coefficient group is `ULift.{1} ℤ`, independent of the scheme's universe. A literal
coefficient map into the terminal fiber product first gives a constant-sheaf morphism
through the native adjunction, and its integral Hom-to-sections map forms the global section.
Neither tested skyscraper nor Godement sections comparison defines that input.

The section `3`, its stalk germ, its Godement unit image, and the actual coefficient-double
image are detected as `3` and `6`. Pullback uses the actual canonical geometric morphism.
Positive derived-section vanishings are outputs of the skyscraper theorems, with no
acyclicity or comparison certificate supplied to the fixture.
-/

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.DerivedSections

namespace MathlibExtTest.SmallEtaleGodementInteger

private abbrev Y := Spec (CommRingCat.of ℝ)
private def y₀ : Y := ⟨⊥, inferInstance⟩
private abbrev Ω := SeparableClosure (Y.residueField y₀)
private abbrev X := Spec (CommRingCat.of Ω)
private abbrev f : X ⟶ Y := smallEtaleCanonicalGeometricMorphism Y y₀
private abbrev A := AddCommGrpCat.{1}
private abbrev M : A := AddCommGrpCat.of (ULift.{1} ℤ)
private abbrev p := smallEtaleGeometricPointCommon.{0,1} f
private abbrev T := Scheme.Etale.mk (𝟙 Y)
private abbrev Q := p.skyscraperSheafFunctor.obj M
private abbrev Γ := Sheaf.Γ Y.smallEtaleTopology A
private abbrev E := smallEtaleGlobalTerminalIso.{0,1} Y
private abbrev eSky := smallEtaleSkyscraperSectionsIso.{0,1} f

private def terminalPoint : p.fiber.obj T := by
  let _ : Unique (p.fiber.obj T) := p.uniqueFiberObj T (identityEtaleIsTerminal Y)
  exact default

private def scale (a : ℤ) : M ⟶ M := AddCommGrpCat.ofHom
  { toFun := fun x => ULift.up (a * x.down)
    map_zero' := by apply ULift.ext; exact mul_zero a
    map_add' := by
      intro x y
      apply ULift.ext
      exact mul_add a x.down y.down }

private def terminalCoefficient (a : ℤ) : M ⟶ Q.obj.obj (op T) :=
  Pi.lift (fun _ : p.fiber.obj T => scale a)

private def integralMap (a : ℤ) : integralSheaf.{0,1} Y ⟶ Q :=
  ((constantSheafAdj Y.smallEtaleTopology A (identityEtaleIsTerminal Y)).homEquiv M Q).symm
    (terminalCoefficient a)

private def integerSection (a : ℤ) : Γ.obj Q := integralHomSections.{0,1} Y Q (integralMap a)

private lemma section_terminal (a : ℤ) :
    E.hom.app Q (integerSection a) = terminalCoefficient a (ULift.up (1 : ℤ)) := by
  have h := ConcreteCategory.congr_hom (E.inv_hom_id_app Q)
    (integralHomTerminal.{0,1} Y Q (integralMap a))
  change E.hom.app Q (E.inv.app Q (integralHomTerminal.{0,1} Y Q (integralMap a))) =
    integralHomTerminal.{0,1} Y Q (integralMap a) at h
  change E.hom.app Q (E.inv.app Q (integralHomTerminal.{0,1} Y Q (integralMap a))) = _
  rw [h]
  dsimp only [integralHomTerminal, AddEquiv.trans_apply, Adjunction.homAddEquiv_apply]
  change ((constantSheafAdj Y.smallEtaleTopology A (identityEtaleIsTerminal Y)).homEquiv M Q)
      (((constantSheafAdj Y.smallEtaleTopology A (identityEtaleIsTerminal Y)).homEquiv M Q).symm
        (terminalCoefficient a)) (ULift.up (1 : ℤ)) = _
  rw [Equiv.apply_symm_apply]

private lemma section_coordinate (a : ℤ) :
    Pi.π (fun _ : p.fiber.obj T => M) terminalPoint (E.hom.app Q (integerSection a)) =
      ULift.up a := by
  rw [section_terminal]
  have h := ConcreteCategory.congr_hom
    (Pi.lift_comp_π (fun _ : p.fiber.obj T => scale a) terminalPoint) (ULift.up (1 : ℤ))
  change Pi.π (fun _ : p.fiber.obj T => M) terminalPoint
    (terminalCoefficient a (ULift.up (1 : ℤ))) = ULift.up (a * 1) at h
  exact h.trans (congrArg ULift.up (mul_one a))

private lemma sky_value (a : ℤ) : eSky.hom.app M (integerSection a) = ULift.up a :=
  (smallEtaleSkyscraperSectionsIso_hom_apply.{0,1} f M terminalPoint (integerSection a)).trans
    (section_coordinate a)

private def germ (a : ℤ) : p.sheafFiber.obj Q :=
  p.toPresheafFiber T terminalPoint Q.obj (E.hom.app Q (integerSection a))

private abbrev stalkCounit : p.sheafFiber.obj Q ⟶ M := p.skyscraperSheafAdjunction.counit.app M

private lemma counit_presheaf : stalkCounit =
    p.skyscraperPresheafHomEquiv.symm (𝟙 Q.obj) := by
  have h := p.skyscraperSheafAdjunction_homEquiv_symm_apply (𝟙 Q)
  change (p.skyscraperSheafAdjunction.homEquiv Q M).symm (𝟙 Q) =
    p.skyscraperPresheafHomEquiv.symm (𝟙 Q.obj) at h
  exact (p.skyscraperSheafAdjunction.homEquiv_symm_id M).symm.trans h

private lemma counit_germ : p.toPresheafFiber T terminalPoint Q.obj ≫ stalkCounit =
    Pi.π (fun _ : p.fiber.obj T => M) terminalPoint := by
  rw [counit_presheaf]
  have h := p.toPresheafFiber_skyscraperPresheafHomEquiv_symm (𝟙 Q.obj) T terminalPoint
  simpa only [NatTrans.id_app, Category.id_comp] using h

private lemma germ_value (a : ℤ) : stalkCounit (germ a) = ULift.up a :=
  (ConcreteCategory.congr_hom counit_germ (E.hom.app Q (integerSection a))).trans
    (section_coordinate a)

example : eSky.hom.app M (integerSection 3) = (ULift.up (3 : ℤ) : ULift.{1} ℤ) := sky_value 3

example : germ 3 ≠ 0 := by
  intro h
  have hv := germ_value 3
  rw [h, map_zero] at hv
  have hz := congrArg ULift.down hv
  norm_num at hz

private abbrev double : Q ⟶ Q := p.skyscraperSheafFunctor.map (scale 2)
private def doubledSection : Γ.obj Q := Γ.map double (integerSection 3)

example : eSky.hom.app M doubledSection = (ULift.up (6 : ℤ) : ULift.{1} ℤ) := by
  have h := smallEtaleSkyscraperSectionsIso_naturality.{0,1} f (scale 2) (integerSection 3)
  rw [sky_value] at h
  exact h.trans (by apply ULift.ext; change (2 : ℤ) * 3 = 6; norm_num)

example : eSky.hom.app M (-integerSection 3) = (ULift.up (-3 : ℤ) : ULift.{1} ℤ) := by
  rw [map_neg, sky_value]

private abbrev L := smallEtaleGodementStalks.{0,1} Y
private abbrev G := smallEtaleGodement.{0,1} Y
private abbrev F := L.obj Q
private abbrev unitQ := (smallEtaleGodementUnit.{0,1} Y).app Q
private abbrev πQ : G.obj Q ⟶ p.skyscraperSheafFunctor.obj (p.sheafFiber.obj Q) :=
  Pi.π (fun y : Y => (smallEtaleGeometricPointCommon.{0,1}
    (smallEtaleCanonicalGeometricMorphism Y y)).skyscraperSheafFunctor.obj (F y)) y₀
private abbrev eG := smallEtaleGodementSectionsComponent.{0,1} Y F

private def unitSection (a : ℤ) : Γ.obj (G.obj Q) := Γ.map unitQ (integerSection a)

private def unitCoordinate (a : ℤ) : p.sheafFiber.obj Q :=
  Pi.π F y₀ (eG.hom (unitSection a))

private lemma unit_coordinate (a : ℤ) : unitCoordinate a = germ a := by
  let η := p.skyscraperSheafAdjunction.unit.app Q
  let π : (p.skyscraperSheafFunctor.obj (p.sheafFiber.obj Q)).obj.obj (op T) ⟶
      p.sheafFiber.obj Q := Pi.π (fun _ : p.fiber.obj T => p.sheafFiber.obj Q) terminalPoint
  have hE : Γ.map η ≫ E.hom.app (p.skyscraperSheafFunctor.obj (p.sheafFiber.obj Q)) =
      E.hom.app Q ≫ η.hom.app (op T) := E.hom.naturality η
  have h : Γ.map unitQ ≫ eG.hom ≫ Pi.π F y₀ =
      E.hom.app Q ≫ p.toPresheafFiber T terminalPoint Q.obj := by
    calc
      _ = Γ.map unitQ ≫ (Γ.map πQ ≫ eSky.hom.app (p.sheafFiber.obj Q)) := by
        rw [smallEtaleGodementSectionsComponent_projection]
      _ = Γ.map (unitQ ≫ πQ) ≫ eSky.hom.app (p.sheafFiber.obj Q) := by
        rw [Γ.map_comp]
        simp only [Category.assoc]
      _ = Γ.map η ≫ eSky.hom.app (p.sheafFiber.obj Q) := by
        rw [smallEtaleGodementUnit_projection]
      _ = Γ.map η ≫ E.hom.app (p.skyscraperSheafFunctor.obj (p.sheafFiber.obj Q)) ≫ π := by
        rw [smallEtaleSkyscraperSectionsIso_hom f (p.sheafFiber.obj Q) terminalPoint]
        simp only [Category.assoc]
      _ = E.hom.app Q ≫ η.hom.app (op T) ≫ π := by
        simpa only [Category.assoc] using congrArg (fun h => h ≫ π) hE
      _ = E.hom.app Q ≫ p.toPresheafFiber T terminalPoint Q.obj := by
        rw [p.skyscraperSheafAdjunction_unit_app_π Q T terminalPoint]
  exact ConcreteCategory.congr_hom h (integerSection a)

example : stalkCounit (unitCoordinate 3) = (ULift.up (3 : ℤ) : ULift.{1} ℤ) := by
  rw [unit_coordinate]
  exact germ_value 3

private def unitGerm (a : ℤ) : p.sheafFiber.obj (G.obj Q) :=
  p.toPresheafFiber T terminalPoint (G.obj Q).obj
    (E.hom.app (G.obj Q) (unitSection a))

private lemma unit_germ (a : ℤ) : unitGerm a = p.sheafFiber.map unitQ (germ a) := by
  have hE := ConcreteCategory.congr_hom (E.hom.naturality unitQ) (integerSection a)
  change E.hom.app (G.obj Q) (unitSection a) =
    unitQ.hom.app (op T) (E.hom.app Q (integerSection a)) at hE
  have h := ConcreteCategory.congr_hom
    (p.toPresheafFiber_naturality unitQ.hom T terminalPoint) (E.hom.app Q (integerSection a))
  change p.sheafFiber.map unitQ (germ a) =
    p.toPresheafFiber T terminalPoint (G.obj Q).obj
      (unitQ.hom.app (op T) (E.hom.app Q (integerSection a))) at h
  exact (congrArg (p.toPresheafFiber T terminalPoint (G.obj Q).obj) hE).trans h.symm

private abbrev unitRetraction := smallEtaleGodementUnitStalkRetraction.{0,1} Y Q y₀

example : unitGerm 3 ≠ 0 := by
  intro hz
  have h := ConcreteCategory.congr_hom
    (smallEtaleGodementUnitStalkRetraction_identity.{0,1} Y Q y₀) (germ 3)
  change unitRetraction (p.sheafFiber.map unitQ (germ 3)) = germ 3 at h
  rw [← unit_germ, hz, map_zero] at h
  have hv := germ_value 3
  rw [← h, map_zero] at hv
  have hbad := congrArg ULift.down hv
  norm_num at hbad

private lemma counit_coefficient : p.sheafFiber.map double ≫ stalkCounit =
    stalkCounit ≫ scale 2 := by
  have h := p.skyscraperSheafAdjunction.counit.naturality (scale 2)
  simpa only [Functor.comp_map, Functor.id_map] using h

private def doubledUnitSection : Γ.obj (G.obj Q) := Γ.map (G.map double) (unitSection 3)

example : stalkCounit (Pi.π F y₀ (eG.hom doubledUnitSection)) =
    (ULift.up (6 : ℤ) : ULift.{1} ℤ) := by
  let b : F ⟶ F := L.map double
  have h := smallEtaleGodementSectionsComponent_naturality.{0,1} Y b
  have hπ := congrArg (fun h => h ≫ Pi.π F y₀) h
  simp only [Category.assoc, Pi.map_π] at hπ
  have hp := ConcreteCategory.congr_hom hπ (unitSection 3)
  change Pi.π F y₀ (eG.hom doubledUnitSection) =
    p.sheafFiber.map double (unitCoordinate 3) at hp
  have hc := ConcreteCategory.congr_hom counit_coefficient (germ 3)
  change stalkCounit (p.sheafFiber.map double (germ 3)) = scale 2 (stalkCounit (germ 3)) at hc
  rw [unit_coordinate] at hp
  rw [hp, hc, germ_value]
  apply ULift.ext
  change (2 : ℤ) * 3 = 6
  norm_num

private abbrev QPull := (smallEtaleInverseImage.{0,1} f).obj Q
private abbrev pX := smallEtaleGeometricPointCommon.{0,1} (𝟙 X)
private abbrev TX := Scheme.Etale.mk (𝟙 X)
private abbrev B0 := (smallEtaleBaseChange f).obj T
private abbrev terminalBaseIso := smallEtaleBaseChangeTerminalIso f

private def baseFiberIso : pX.fiber.obj B0 ≅ p.fiber.obj T := by
  simpa only [Category.id_comp] using
    (smallEtaleBaseChangeCommonPointFiberIso.{0,1} f (𝟙 X)).app T

private def pullbackStalkIso : pX.sheafFiber.obj QPull ≅ p.sheafFiber.obj Q := by
  simpa only [Category.id_comp] using
    (smallEtaleInverseImageCommonGeometricStalkIso.{0,1} f (𝟙 X)).app Q

private def basePoint : pX.fiber.obj B0 := baseFiberIso.inv terminalPoint
private def sourcePoint : pX.fiber.obj TX := pX.fiber.map terminalBaseIso.hom basePoint
private abbrev pullbackUnit := (smallEtaleInverseImageAdjunction.{0,1} f).unit.app Q

private def baseUnitSection : QPull.obj.obj (op B0) :=
  pullbackUnit.hom.app (op T) (E.hom.app Q (integerSection 3))

private def baseUnitGerm : pX.sheafFiber.obj QPull :=
  pX.toPresheafFiber B0 basePoint QPull.obj baseUnitSection

private def pullbackSection : (Sheaf.Γ X.smallEtaleTopology A).obj QPull :=
  (smallEtalePullbackGlobalSections.{0,1} f).app Q (integerSection 3)

private def pullbackGerm : pX.sheafFiber.obj QPull :=
  pX.toPresheafFiber TX sourcePoint QPull.obj
    ((smallEtaleGlobalTerminalIso.{0,1} X).hom.app QPull pullbackSection)

private lemma base_germ_transfer : pullbackStalkIso.inv (germ 3) = baseUnitGerm := by
  have h := smallEtaleInverseImageCommonGeometricStalkIso_inv_original_germ.{0,1}
    f (𝟙 X) Q T
  simp only [Category.id_comp] at h
  have hp := ConcreteCategory.congr_hom (h terminalPoint) (E.hom.app Q (integerSection 3))
  simpa only [pullbackStalkIso, baseFiberIso, basePoint, baseUnitGerm, baseUnitSection,
    pullbackUnit, germ, Category.id_comp] using hp

private lemma source_point_back : pX.fiber.map terminalBaseIso.inv sourcePoint = basePoint := by
  have h := ConcreteCategory.congr_hom (pX.fiber.mapIso terminalBaseIso).hom_inv_id basePoint
  simpa only [Functor.mapIso_hom, Functor.mapIso_inv, ConcreteCategory.comp_apply,
    ConcreteCategory.id_apply, sourcePoint] using h

private lemma pullback_germ_is_unit_germ : pullbackGerm = baseUnitGerm := by
  have hT := ConcreteCategory.congr_hom
    (smallEtalePullbackGlobalSections_terminal_section.{0,1} f Q) (integerSection 3)
  change (smallEtaleGlobalTerminalIso.{0,1} X).hom.app QPull pullbackSection =
    QPull.obj.map terminalBaseIso.inv.op baseUnitSection at hT
  have h := ConcreteCategory.congr_hom
    (pX.toPresheafFiber_w terminalBaseIso.inv sourcePoint QPull.obj) baseUnitSection
  change pX.toPresheafFiber TX sourcePoint QPull.obj
      (QPull.obj.map terminalBaseIso.inv.op baseUnitSection) =
    pX.toPresheafFiber B0 (pX.fiber.map terminalBaseIso.inv sourcePoint) QPull.obj
      baseUnitSection at h
  rw [source_point_back] at h
  exact (congrArg (pX.toPresheafFiber TX sourcePoint QPull.obj) hT).trans h

private lemma pullback_germ_value : stalkCounit (pullbackStalkIso.hom pullbackGerm) =
    (ULift.up (3 : ℤ) : ULift.{1} ℤ) := by
  have h := congrArg pullbackStalkIso.hom base_germ_transfer
  have hc := ConcreteCategory.congr_hom pullbackStalkIso.inv_hom_id (germ 3)
  change pullbackStalkIso.hom (pullbackStalkIso.inv (germ 3)) = germ 3 at hc
  have hp : pullbackStalkIso.hom baseUnitGerm = germ 3 := h.symm.trans hc
  rw [pullback_germ_is_unit_germ, hp]
  exact germ_value 3

example : stalkCounit (pullbackStalkIso.hom pullbackGerm) =
    (ULift.up (3 : ℤ) : ULift.{1} ℤ) := pullback_germ_value

example : pullbackSection ≠ 0 := by
  intro h
  have hv := pullback_germ_value
  simp only [pullbackGerm, h, map_zero] at hv
  have hz := congrArg ULift.down hv
  norm_num at hz

example : IsZero ((Γ.rightDerived 1).obj Q) :=
  smallEtaleSkyscraperDerivedSections_succ_isZero.{0,1} f M 0

example : IsZero ((Γ.rightDerived 1).obj (G.obj Q)) :=
  smallEtaleGodementDerivedSections_succ_isZero.{0,1} Y F 0

end MathlibExtTest.SmallEtaleGodementInteger
