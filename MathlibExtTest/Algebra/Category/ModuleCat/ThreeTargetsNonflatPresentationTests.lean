/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.CategoryTheory.Adjunction.Limits
public import MathlibExt.CategoryTheory.Abelian.RightDerived.Additive
public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactPostcompositionThreeTargets
public import MathlibExt.CategoryTheory.Abelian.RightDerived.VariableTargetDiagramTransport
public import MathlibExt.CategoryTheory.Abelian.RightDerived.CochainReaderTargetTransport
public import MathlibExtTest.Algebra.Category.ModuleCat.ThreeLocalizationUnitAndBoundaryTests

/-!
# A nonflat integer presentation through three exact targets

The original integer presentation of ZMod 3 defines a native three-term
cochain complex. Applying Hom(ZMod 3,-) gives an original nonzero degree-two
class. Its explicit reader maps it to the previously constructed nonzero
ordinary derived boundary; no identification of naive homology with a
derived functor is assumed.

Three native integer-module/abelian-group equivalence targets preserve
the original degree-zero unit and degree-one boundary. Scalar three kills
the transported boundary, while scalar two changes it and remains nonzero.
Every reader is constructed before its value is computed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace MathlibExtTest.ThreeTargetsNonflatPresentation

open ThreeLocalizationDerivedCoefficients ThreeLocalizationUnitAndBoundary

/-- The native three-term complex of the original integer short exact presentation. -/
abbrev presentationObjects : ℕ → C
  | 0 => integers
  | 1 => integers
  | 2 => torsion
  | _ + 3 => 0

/-- Its two original differentials are the presentation maps. -/
def presentationDifferential : ∀ n, presentationObjects n ⟶ presentationObjects (n + 1)
  | 0 => sequence.f
  | 1 => sequence.g
  | 2 => 0
  | _ + 3 => 0

/-- The first square is the original short-complex equation. -/
theorem presentationSquare (n : ℕ) :
    presentationDifferential n ≫ presentationDifferential (n + 1) = 0 := by
  cases n with
  | zero => exact sequence.zero
  | succ n =>
      cases n with
      | zero => exact comp_zero
      | succ n =>
          cases n with
          | zero => exact zero_comp
          | succ n => exact zero_comp

/-- Native cochain construction retains all three original objects and maps. -/
abbrev presentation :=
  CochainComplex.of presentationObjects presentationDifferential presentationSquare

/-- The mapped complex uses the original representable and its literal mapped differentials. -/
abbrev mappedPresentation := (T.mapHomologicalComplex (.up ℕ)).obj presentation

/-- The coefficient object is the original nonflat ZMod 3 integer module. -/
example : ¬ Module.Flat ℤ (ZMod 3) := torsion_not_flat

/-- The middle mapped object is zero because Hom(ZMod 3,ℤ) is zero. -/
theorem mapped_middle_isZero : IsZero (mappedPresentation.X 1) :=
  hom_to_integers_isZero

/-- The incoming mapped differential vanishes on that actual zero source. -/
theorem mapped_d_one_two : mappedPresentation.d 1 2 = 0 :=
  mapped_middle_isZero.eq_of_src _ _

/-- The outgoing mapped differential is the original mapped zero differential. -/
theorem mapped_d_two_three : mappedPresentation.d 2 3 = 0 := by
  change T.map (0 : torsion ⟶ (0 : C)) = 0
  exact Functor.map_zero T _ _

/-- Identity coefficients lift to original cycles before any homology reader. -/
def coefficientCycle : T.obj torsion ⟶ mappedPresentation.cycles 2 :=
  mappedPresentation.liftCycles (𝟙 _) 3 ((ComplexShape.up ℕ).next_eq' rfl) (by
    rw [Category.id_comp, mapped_d_two_three])

/-- The cycle inclusion reads the original coefficient. -/
@[reassoc]
theorem coefficientCycle_i : coefficientCycle ≫ mappedPresentation.iCycles 2 = 𝟙 _ :=
  mappedPresentation.liftCycles_i _ _ _ _

/-- The original opcycle reader exists because the incoming differential is zero. -/
def opcycleReader : mappedPresentation.opcycles 2 ⟶ T.obj torsion :=
  mappedPresentation.descOpcycles (𝟙 _) 1 ((ComplexShape.up ℕ).prev_eq' rfl) (by
    rw [mapped_d_one_two, zero_comp])

/-- This reader retains the original opcycle projection. -/
@[reassoc]
theorem opcycleReader_p : mappedPresentation.pOpcycles 2 ≫ opcycleReader = 𝟙 _ :=
  mappedPresentation.p_descOpcycles _ _ _ _

/-- Native homology inclusion followed by the actual opcycle reader. -/
def presentationHomologyReader : mappedPresentation.homology 2 ⟶ T.obj torsion :=
  mappedPresentation.homologyι 2 ≫ opcycleReader

/-- The cycle-to-homology map is read as the original identity coefficient. -/
@[reassoc]
theorem coefficientCycle_homology_reader :
    coefficientCycle ≫ mappedPresentation.homologyπ 2 ≫ presentationHomologyReader = 𝟙 _ := by
  change coefficientCycle ≫ (mappedPresentation.sc 2).homologyπ ≫
      (mappedPresentation.sc 2).homologyι ≫ opcycleReader = 𝟙 _
  rw [← Category.assoc (mappedPresentation.sc 2).homologyπ,
    (mappedPresentation.sc 2).homology_π_ι, Category.assoc,
    opcycleReader_p, Category.comp_id, coefficientCycle_i]

/-- The original mapped cochain class comes from its native cycle and homology projection. -/
def originalPresentationClass : mappedPresentation.homology 2 :=
  mappedPresentation.homologyπ 2 (coefficientCycle (𝟙 torsion))

/-- Its reader is the original endomorphism of the nonflat coefficient object. -/
theorem originalPresentationClass_read :
    presentationHomologyReader originalPresentationClass = (𝟙 torsion : torsion ⟶ torsion) :=
  congrArg (fun f : T.obj torsion ⟶ T.obj torsion => f (𝟙 torsion))
    coefficientCycle_homology_reader

/-- This is an original nonzero class in the mapped cochain complex. -/
theorem originalPresentationClass_ne_zero : originalPresentationClass ≠ 0 := by
  intro h
  have hi : (𝟙 torsion : torsion ⟶ torsion) = 0 := by
    simpa only [h, map_zero] using originalPresentationClass_read.symm
  exact (by decide : (1 : ZMod 3) ≠ 0) (congrArg (fun f => f (1 : ZMod 3)) hi)

/-- An explicit map from the naive cochain class to the original ordinary derived boundary. -/
def presentationBoundaryReader : mappedPresentation.homology 2 ⟶
    (T.rightDerived 1).obj integers :=
  presentationHomologyReader ≫ T.toRightDerivedZero.app torsion ≫ boundary

/-- The same coefficient is sent through the original unit and connecting map. -/
theorem originalPresentationClass_boundary :
    presentationBoundaryReader originalPresentationClass = boundary identityClass := by
  change boundary (T.toRightDerivedZero.app torsion
    (presentationHomologyReader originalPresentationClass)) = _
  rw [originalPresentationClass_read]
  rfl

/-- The explicit bridge does not annihilate the original mapped-complex class. -/
theorem presentationBoundaryReader_nonzero :
    presentationBoundaryReader originalPresentationClass ≠ 0 := by
  rw [originalPresentationClass_boundary]
  exact boundary_identity_ne_zero

/-- The actual integer-module/abelian-group equivalence. -/
abbrev integerEquivalence : ModuleCat.{0} ℤ ≌ AddCommGrpCat.{0} :=
  (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).asEquivalence

/-- First and third targets are native inverse equivalence functors. -/
abbrev G := integerEquivalence.inverse

/-- The middle exact target is the original forgetful functor. -/
abbrev H := integerEquivalence.functor

/-- The native counit identifies each inverse/forgetful pair. -/
abbrev ε : G ⋙ H ≅ 𝟭 AddCommGrpCat.{0} := integerEquivalence.counitIso

/-- The three actual targets used by the general comparison. -/
abbrev target := (G ⋙ H) ⋙ G

/-- The final forgetful readout is an earned composite of native counits. -/
def targetReadout : target ⋙ H ≅ 𝟭 AddCommGrpCat.{0} :=
  Functor.associator (G ⋙ H) G H ≪≫
    Functor.isoWhiskerLeft (G ⋙ H) ε ≪≫
    Functor.rightUnitor (G ⋙ H) ≪≫ ε

/-- The original representable followed by the three exact targets. -/
abbrev P : C ⥤ ModuleCat.{0} ℤ := T ⋙ target

/-- A direct reader through the canonical comparison and native counits. -/
def directReader (n : ℕ) (X : C) : H.obj ((P.rightDerived n).obj X) ⟶
    (T.rightDerived n).obj X :=
  H.map ((T.rightDerivedCompIso target n).hom.app X) ≫
    targetReadout.hom.app ((T.rightDerived n).obj X)

/-- The staged reader retains all three target comparison maps. -/
def stagedReader (n : ℕ) (X : C) : H.obj ((P.rightDerived n).obj X) ⟶
    (T.rightDerived n).obj X :=
  H.map ((((T ⋙ G) ⋙ H).rightDerivedCompIso G n).hom.app X ≫
      G.map (((T ⋙ G).rightDerivedCompIso H n).hom.app X) ≫
      G.map (H.map ((T.rightDerivedCompIso G n).hom.app X))) ≫
    targetReadout.hom.app ((T.rightDerived n).obj X)

/-- Associativity of the actual public comparisons identifies both readers. -/
theorem readers_eq (n : ℕ) (X : C) : directReader n X = stagedReader n X := by
  dsimp only [directReader, stagedReader, target]
  rw [Functor.rightDerivedCompIso_three_targets_hom_app T G H G n X]

/-- The direct reader carries the original unit through the native counit. -/
theorem directReader_unit (X : C) :
    H.map (P.toRightDerivedZero.app X) ≫ directReader 0 X =
      targetReadout.hom.app (T.obj X) ≫ T.toRightDerivedZero.app X := by
  have hu : P.toRightDerivedZero.app X ≫ (T.rightDerivedCompIso target 0).hom.app X =
      target.map (T.toRightDerivedZero.app X) :=
    Functor.toRightDerivedZero_comp_rightDerivedCompIso_hom_app T target X
  dsimp only [directReader]
  rw [← Category.assoc, ← H.map_comp, hu]
  exact targetReadout.hom.naturality (T.toRightDerivedZero.app X)

/-- The same original unit is preserved by the three-stage reader. -/
theorem stagedReader_unit (X : C) :
    H.map (P.toRightDerivedZero.app X) ≫ stagedReader 0 X =
      targetReadout.hom.app (T.obj X) ≫ T.toRightDerivedZero.app X := by
  rw [← readers_eq]
  exact directReader_unit X

/-- Lift the original identity through native counits, then through the original unit. -/
def rawIdentity : (P.rightDerived 0).obj torsion :=
  P.toRightDerivedZero.app torsion ((targetReadout.app (T.obj torsion)).inv (𝟙 torsion))

/-- The native unit reader returns the original identity coefficient class. -/
theorem rawIdentity_read : directReader 0 torsion rawIdentity = identityClass := by
  have hu := congrArg
    (fun f => f ((targetReadout.app (T.obj torsion)).inv (𝟙 torsion)))
    (directReader_unit torsion)
  change directReader 0 torsion rawIdentity = T.toRightDerivedZero.app torsion
    ((targetReadout.app (T.obj torsion)).hom
      ((targetReadout.app (T.obj torsion)).inv (𝟙 torsion))) at hu
  have hi := congrArg (fun f : T.obj torsion ⟶ T.obj torsion => f (𝟙 torsion))
    (targetReadout.app (T.obj torsion)).inv_hom_id
  rw [hi] at hu
  exact hu

/-- The original sequence defines the boundary after all three exact targets. -/
abbrev newBoundary := (Functor.rightDerivedConnecting P 0).app shortExactSequence

/-- This derived class is produced by the original unit and boundary, before its reader. -/
def rawBoundary : (P.rightDerived 1).obj integers := newBoundary rawIdentity

/-- The reader preserves the original connecting map. -/
theorem directReader_connecting :
    directReader 0 torsion ≫ boundary =
      H.map newBoundary ≫ directReader 1 integers := by
  let c₀ := (T.rightDerivedCompIso target 0).hom.app torsion
  let c₁ := (T.rightDerivedCompIso target 1).hom.app integers
  have hd : c₀ ≫ target.map boundary = newBoundary ≫ c₁ :=
    Functor.rightDerivedCompIso_hom_connecting_app T target 0 shortExactSequence
  have hn : H.map (target.map boundary) ≫
      targetReadout.hom.app ((T.rightDerived 1).obj integers) =
      targetReadout.hom.app ((T.rightDerived 0).obj torsion) ≫ boundary :=
    targetReadout.hom.naturality boundary
  dsimp only [directReader]
  rw [Category.assoc, ← hn, ← Category.assoc, ← H.map_comp, hd,
    H.map_comp, Category.assoc]

/-- The three-target class reads as the same nonzero original ordinary derived class. -/
theorem rawBoundary_read : directReader 1 integers rawBoundary = boundary identityClass := by
  have h := congrArg (fun f => f rawIdentity) directReader_connecting
  change boundary (directReader 0 torsion rawIdentity) =
    directReader 1 integers rawBoundary at h
  rw [rawIdentity_read] at h
  exact h.symm

/-- The transported original derived class is nonzero. -/
theorem rawBoundary_ne_zero : rawBoundary ≠ 0 := by
  intro h
  apply boundary_identity_ne_zero
  simpa only [h, map_zero] using rawBoundary_read.symm

/-- The three-stage reader returns that same original boundary. -/
theorem rawBoundary_staged_read :
    stagedReader 1 integers rawBoundary = boundary identityClass := by
  rw [← readers_eq]
  exact rawBoundary_read

/-- Scalar three on the source presentation kills the same transported boundary. -/
theorem derived_three_kills_rawBoundary :
    (P.rightDerived 1).map (α.app integers) rawBoundary = 0 := by
  have h := (Functor.rightDerivedConnecting P 0).naturality scalarSequenceMap
  change (P.rightDerived 0).map (α.app torsion) ≫ newBoundary =
    newBoundary ≫ (P.rightDerived 1).map (α.app integers) at h
  rw [torsion_scalar_three_zero, Functor.map_zero, zero_comp] at h
  exact congrArg (fun f => f rawIdentity) h.symm

/-- The original boundary has order dividing three in the actual target module. -/
theorem three_smul_rawBoundary : (3 : ℕ) • rawBoundary = 0 := by
  have h := derived_three_kills_rawBoundary
  change ((P.rightDerived 1).map ((3 : ℕ) • (𝟙 integers))) rawBoundary = 0 at h
  rw [Functor.map_nsmul, Functor.map_id] at h
  change (3 : ℕ) • rawBoundary = 0 at h
  exact h

/-- Scalar two changes the original nonzero transported class. -/
theorem two_smul_rawBoundary_ne : (2 : ℕ) • rawBoundary ≠ rawBoundary := by
  intro h
  have hz : rawBoundary = 0 := by
    have hs : rawBoundary + rawBoundary = rawBoundary := by
      simpa only [two_nsmul] using h
    exact add_left_cancel (show rawBoundary + rawBoundary = rawBoundary + 0 by
      simpa only [add_zero] using hs)
  exact rawBoundary_ne_zero hz

/-- Scalar two does not annihilate the original order-three class. -/
theorem two_smul_rawBoundary_ne_zero : (2 : ℕ) • rawBoundary ≠ 0 := by
  intro h
  have hx : (3 : ℕ) • rawBoundary = rawBoundary := by
    calc
      (3 : ℕ) • rawBoundary = (2 : ℕ) • rawBoundary + rawBoundary := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul]
      _ = rawBoundary := by rw [h, zero_add]
  exact rawBoundary_ne_zero (hx.symm.trans three_smul_rawBoundary)

/-- The actual derived scalar-three map is not monic on its original kernel witness. -/
theorem derived_three_not_mono : ¬ Mono ((P.rightDerived 1).map (α.app integers)) := by
  intro h
  letI := h
  have hi := (ModuleCat.mono_iff_injective ((P.rightDerived 1).map (α.app integers))).mp h
  exact rawBoundary_ne_zero (hi (by
    simpa only [map_zero] using derived_three_kills_rawBoundary))

/-- The same original class rules out invertibility of that derived map. -/
theorem derived_three_not_isIso : ¬ IsIso ((P.rightDerived 1).map (α.app integers)) := by
  intro h
  letI := h
  exact derived_three_not_mono inferInstance

/-- The original mapped cochain homology object is nonzero. -/
theorem mapped_homology_not_isZero : ¬ IsZero (mappedPresentation.homology 2) := by
  intro h
  have hz := congrArg
    (fun f : mappedPresentation.homology 2 ⟶ mappedPresentation.homology 2 =>
      f originalPresentationClass) (h.eq_of_src (𝟙 _) 0)
  exact originalPresentationClass_ne_zero (by simpa only [map_zero] using hz)


/-- The last exact target has the actual scalar-three coefficient endomorphism. -/
abbrev targetThree : G ⟶ G := 3 • 𝟙 G

/-- The corresponding native derived coefficient map on the original source object. -/
abbrev lastTargetDerivedThree : (P.rightDerived 1).obj integers ⟶
    (P.rightDerived 1).obj integers :=
  (NatTrans.rightDerived (Functor.whiskerLeft ((T ⋙ G) ⋙ H) targetThree) 1).app integers

/-- Its last-target comparison is the same third-stage comparison from the reader. -/
abbrev lastTargetComparison : (P.rightDerived 1).obj integers ⟶
    G.obj ((((T ⋙ G) ⋙ H).rightDerived 1).obj integers) :=
  (((T ⋙ G) ⋙ H).rightDerivedCompIso G 1).hom.app integers

/-- Naturality reads the actual coefficient-three map as scalar three on the target class. -/
theorem lastTargetDerivedThree_comparison :
    lastTargetComparison (lastTargetDerivedThree rawBoundary) =
      (3 : ℕ) • lastTargetComparison rawBoundary := by
  have h := congrArg (fun f => f rawBoundary)
    (Functor.rightDerivedCompIso_hom_naturality_target_app
      ((T ⋙ G) ⋙ H) G G targetThree 1 integers)
  change lastTargetComparison (lastTargetDerivedThree rawBoundary) =
    (3 : ℕ) • lastTargetComparison rawBoundary at h
  exact h

/-- The original class is not annihilated by its canonical last-target comparison. -/
theorem lastTargetComparison_rawBoundary_ne_zero : lastTargetComparison rawBoundary ≠ 0 := by
  intro h
  have hi := ((ConcreteCategory.isIso_iff_bijective lastTargetComparison).mp
    inferInstance).injective
  exact rawBoundary_ne_zero (hi (by simpa only [map_zero] using h))

/-- The noninvertible target coefficient kills the same original derived boundary. -/
theorem lastTargetDerivedThree_kills_rawBoundary :
    lastTargetDerivedThree rawBoundary = 0 := by
  have hz : (3 : ℕ) • lastTargetComparison rawBoundary = 0 := by
    rw [← map_nsmul, three_smul_rawBoundary, map_zero]
  have hi := ((ConcreteCategory.isIso_iff_bijective lastTargetComparison).mp
    inferInstance).injective
  apply hi
  simpa only [map_zero, hz] using lastTargetDerivedThree_comparison

/-- Its original nonzero witness rules out monicity. -/
theorem lastTargetDerivedThree_not_mono : ¬ Mono lastTargetDerivedThree := by
  intro h
  letI := h
  have hi := (ModuleCat.mono_iff_injective lastTargetDerivedThree).mp h
  exact rawBoundary_ne_zero (hi (by
    simpa only [map_zero] using lastTargetDerivedThree_kills_rawBoundary))

/-- The last-target coefficient acts as a nonidentity map on the original derived object. -/
theorem lastTargetDerivedThree_ne_identity : lastTargetDerivedThree ≠ 𝟙 _ := by
  intro h
  have hz := lastTargetDerivedThree_kills_rawBoundary
  rw [h] at hz
  change rawBoundary = 0 at hz
  exact rawBoundary_ne_zero hz

/-- A native constant Fin-two diagram uses the actual last target. -/
abbrev targetDiagram : Fin 2 ⥤ (AddCommGrpCat.{0} ⥤ ModuleCat.{0} ℤ) :=
  (Functor.const (Fin 2)).obj G

/-- The diagram coefficient is the same noninvertible scalar-three transformation. -/
abbrev targetDiagramThree : targetDiagram ⟶ targetDiagram :=
  (Functor.const (Fin 2)).map targetThree

/-- The comparison of this diagram retains the same original target-coefficient map. -/
theorem targetDiagramThree_transport :
    Functor.rightDerivedMappedDiagramMap
        (targetDiagram ⋙ (Functor.whiskeringLeft C AddCommGrpCat.{0} (ModuleCat.{0} ℤ)).obj
          ((T ⋙ G) ⋙ H))
        (targetDiagram ⋙ (Functor.whiskeringLeft C AddCommGrpCat.{0} (ModuleCat.{0} ℤ)).obj
          ((T ⋙ G) ⋙ H))
        (Functor.whiskerRight targetDiagramThree
          ((Functor.whiskeringLeft C AddCommGrpCat.{0} (ModuleCat.{0} ℤ)).obj ((T ⋙ G) ⋙ H)))
        (𝟭 (ModuleCat.{0} ℤ)) 1 ≫
        (Functor.variableTargetDiagramTransportIso ((T ⋙ G) ⋙ H) targetDiagram 1).hom =
      (Functor.variableTargetDiagramTransportIso ((T ⋙ G) ⋙ H) targetDiagram 1).hom ≫
        Functor.whiskerRight targetDiagramThree
          ((Functor.whiskeringLeft C AddCommGrpCat.{0} (ModuleCat.{0} ℤ)).obj
            (((T ⋙ G) ⋙ H).rightDerived 1)) :=
  Functor.variableTargetDiagramTransportIso_target_naturality
    ((T ⋙ G) ⋙ H) targetDiagram targetDiagram targetDiagramThree 1

/-- Transport the reader of the same original degree-two cochain class through three targets. -/
abbrev transportedPresentationBoundaryReader :=
  Functor.cochainDerivedReaderTargetTransport (.up ℕ) 2 T target presentation 1 integers
    presentationBoundaryReader

/-- Exact faithful targets retain the nonzero original cochain-to-derived reader. -/
theorem transportedPresentationBoundaryReader_ne_zero :
    transportedPresentationBoundaryReader ≠ 0 := by
  intro h
  have hr : presentationBoundaryReader = 0 :=
    (Functor.cochainDerivedReaderTargetTransport_eq_zero_iff
      (.up ℕ) 2 T target presentation 1 integers presentationBoundaryReader).mp h
  exact presentationBoundaryReader_nonzero (by simp [hr])

end MathlibExtTest.ThreeTargetsNonflatPresentation
