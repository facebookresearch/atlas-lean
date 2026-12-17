/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactPostcompositionCoherence
public import MathlibExtTest.Algebra.Category.ModuleCat.ThreeLocalizationUnitAndBoundaryTests

/-!
# A nonzero boundary through two exact target functors

The integer-module/abelian-group equivalence supplies two exact target functors.
The original identity coefficient of ℤ/3 gives a degree-zero class through the
ordinary derived unit. Its boundary is read by both the direct and two-stage
comparison as the same original nonzero degree-one class.

The derived scalar-three map kills this new boundary class and is not invertible.
The final forgetful functor to types reads the same class; all derived comparison
and composition laws take place in abelian categories.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.TwoExactTargetsThreeBoundary

open ThreeLocalizationDerivedCoefficients ThreeLocalizationUnitAndBoundary

/-- The native equivalence from integer modules to abelian groups. -/
abbrev integerModuleEquivalence : ModuleCat.{0} ℤ ≌ AddCommGrpCat.{0} :=
  (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).asEquivalence

/-- The first exact target functor, from abelian groups to integer modules. -/
abbrev G := integerModuleEquivalence.inverse

/-- The second exact target functor, forgetting the integer-module structure. -/
abbrev H := integerModuleEquivalence.functor

/-- The native counit identifies the two successive targets with abelian groups. -/
abbrev ε : G ⋙ H ≅ 𝟭 AddCommGrpCat.{0} := integerModuleEquivalence.counitIso

/-- The original representable followed by the two exact targets. -/
abbrev P : C ⥤ AddCommGrpCat.{0} := T ⋙ (G ⋙ H)

/-- The direct comparison followed by the native counit gives an original-class reader. -/
def directReader (n : ℕ) (X : C) :
    (P.rightDerived n).obj X ⟶ (T.rightDerived n).obj X :=
  (T.rightDerivedCompIso (G ⋙ H) n).hom.app X ≫
    ε.hom.app ((T.rightDerived n).obj X)

/-- The two-stage reader uses both original target comparisons and the same counit. -/
def stagedReader (n : ℕ) (X : C) :
    (P.rightDerived n).obj X ⟶ (T.rightDerived n).obj X :=
  (((T ⋙ G).rightDerivedCompIso H n).hom.app X ≫
    H.map ((T.rightDerivedCompIso G n).hom.app X)) ≫
      ε.hom.app ((T.rightDerived n).obj X)

/-- Exact-target composition coherence identifies the two readers in every degree. -/
theorem readers_eq (n : ℕ) (X : C) : directReader n X = stagedReader n X := by
  dsimp only [directReader, stagedReader]
  rw [Functor.rightDerivedCompIso_comp_hom_app T G H n X]

/-- The two-stage reader preserves the original ordinary degree-zero unit. -/
theorem unit_reader (X : C) :
    P.toRightDerivedZero.app X ≫ stagedReader 0 X =
      ε.hom.app (T.obj X) ≫ T.toRightDerivedZero.app X := by
  let c := ((T ⋙ G).rightDerivedCompIso H 0).hom.app X ≫
    H.map ((T.rightDerivedCompIso G 0).hom.app X)
  let q := ε.hom.app ((T.rightDerived 0).obj X)
  have hu : P.toRightDerivedZero.app X ≫ c = H.map (G.map (T.toRightDerivedZero.app X)) :=
    Functor.toRightDerivedZero_comp_two_rightDerivedCompIso_hom_app T G H X
  have hn : H.map (G.map (T.toRightDerivedZero.app X)) ≫ q =
      ε.hom.app (T.obj X) ≫ T.toRightDerivedZero.app X :=
    ε.hom.naturality (T.toRightDerivedZero.app X)
  exact (Category.assoc (P.toRightDerivedZero.app X) c q).symm.trans
    ((congrArg (fun f => f ≫ q) hu).trans hn)

/-- The raw identity coefficient is lifted by the native counit, then by the original unit. -/
def rawIdentity : (P.rightDerived 0).obj torsion :=
  P.toRightDerivedZero.app torsion ((ε.app (T.obj torsion)).inv (𝟙 torsion))

/-- The two-stage degree-zero reader returns the original identity coefficient class. -/
theorem rawIdentity_staged : stagedReader 0 torsion rawIdentity = identityClass := by
  have h := congrArg
    (fun f => f ((ε.app (T.obj torsion)).inv (𝟙 torsion))) (unit_reader torsion)
  change stagedReader 0 torsion rawIdentity =
    T.toRightDerivedZero.app torsion
      ((ε.app (T.obj torsion)).hom ((ε.app (T.obj torsion)).inv (𝟙 torsion))) at h
  have hi : (ε.app (T.obj torsion)).hom ((ε.app (T.obj torsion)).inv (𝟙 torsion)) =
      (𝟙 torsion : torsion ⟶ torsion) :=
    congrArg (fun f : T.obj torsion ⟶ T.obj torsion => f (𝟙 torsion))
      (ε.app (T.obj torsion)).inv_hom_id
  rw [hi] at h
  exact h

/-- The direct degree-zero reader returns the same original identity class. -/
theorem rawIdentity_direct : directReader 0 torsion rawIdentity = identityClass := by
  rw [readers_eq, rawIdentity_staged]

/-- The original ordinary connecting map after the two exact targets. -/
abbrev newBoundary := (Functor.rightDerivedConnecting P 0).app shortExactSequence

/-- The same integer short exact sequence produces the new degree-one boundary class. -/
def rawBoundary : (P.rightDerived 1).obj integers := newBoundary rawIdentity

/-- The native two-target connecting square and counit naturality preserve the original boundary. -/
theorem stagedReader_connecting :
    stagedReader 0 torsion ≫ boundary = newBoundary ≫ stagedReader 1 integers := by
  let c₀ := ((T ⋙ G).rightDerivedCompIso H 0).hom.app torsion ≫
    H.map ((T.rightDerivedCompIso G 0).hom.app torsion)
  let c₁ := ((T ⋙ G).rightDerivedCompIso H 1).hom.app integers ≫
    H.map ((T.rightDerivedCompIso G 1).hom.app integers)
  let q₀ := ε.hom.app ((T.rightDerived 0).obj torsion)
  let q₁ := ε.hom.app ((T.rightDerived 1).obj integers)
  have hd : c₀ ≫ H.map (G.map boundary) = newBoundary ≫ c₁ :=
    Functor.rightDerivedCompIso_two_targets_connecting_app T G H 0 shortExactSequence
  have hn : H.map (G.map boundary) ≫ q₁ = q₀ ≫ boundary := ε.hom.naturality boundary
  change (c₀ ≫ q₀) ≫ boundary = newBoundary ≫ (c₁ ≫ q₁)
  calc
    _ = c₀ ≫ (H.map (G.map boundary) ≫ q₁) :=
      (Category.assoc c₀ q₀ boundary).trans (congrArg (fun f => c₀ ≫ f) hn.symm)
    _ = (newBoundary ≫ c₁) ≫ q₁ :=
      (Category.assoc c₀ (H.map (G.map boundary)) q₁).symm.trans
        (congrArg (fun f => f ≫ q₁) hd)
    _ = _ := Category.assoc _ _ _

/-- The two-stage reader carries the new boundary to the original nonzero boundary class. -/
theorem rawBoundary_staged :
    stagedReader 1 integers rawBoundary = boundary identityClass := by
  have h := congrArg (fun f => f rawIdentity) stagedReader_connecting
  change boundary (stagedReader 0 torsion rawIdentity) =
    stagedReader 1 integers rawBoundary at h
  rw [rawIdentity_staged] at h
  exact h.symm

/-- The direct reader gives the same boundary class through the native underlying-type functor. -/
theorem rawBoundary_direct_type :
    (forget AddCommGrpCat.{0}).map (directReader 1 integers) rawBoundary =
      boundary identityClass := by
  change directReader 1 integers rawBoundary = boundary identityClass
  rw [readers_eq]
  exact rawBoundary_staged

/-- The new boundary class is nonzero, as witnessed by its original two-stage readout. -/
theorem rawBoundary_ne_zero : rawBoundary ≠ 0 := by
  intro h
  have hr := rawBoundary_staged
  rw [h, map_zero] at hr
  exact boundary_identity_ne_zero hr.symm

/-- The original source scalar-three map kills the new degree-one class. -/
theorem derived_three_kills_rawBoundary :
    (P.rightDerived 1).map (α.app integers) rawBoundary = 0 := by
  have h := (Functor.rightDerivedConnecting P 0).naturality scalarSequenceMap
  change (P.rightDerived 0).map (α.app torsion) ≫ newBoundary =
    newBoundary ≫ (P.rightDerived 1).map (α.app integers) at h
  rw [torsion_scalar_three_zero, Functor.map_zero, zero_comp] at h
  exact congrArg (fun f => f rawIdentity) h.symm

/-- A nonzero class killed by the source scalar-three map prevents its derived map
from being an isomorphism. -/
theorem derived_three_not_isIso :
    ¬ IsIso ((P.rightDerived 1).map (α.app integers)) := by
  intro h
  letI := h
  have hi := (AddCommGrpCat.mono_iff_injective ((P.rightDerived 1).map (α.app integers))).mp
    inferInstance
  exact rawBoundary_ne_zero (hi (by simpa only [map_zero] using derived_three_kills_rawBoundary))

end MathlibExtTest.TwoExactTargetsThreeBoundary
