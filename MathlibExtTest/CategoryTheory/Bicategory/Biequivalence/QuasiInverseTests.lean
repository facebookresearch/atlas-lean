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

public import MathlibExt.CategoryTheory.Bicategory.Biequivalence.Inverse.QuasiInverse

import Batteries.Tactic.Lint

/-!
# Public clients for the chosen quasi-inverse
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor.QuasiInversePublicClients

open Bicategory
open IsBiequivalence
open scoped Pseudofunctor.StrongTrans

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {F : B ⥤ᵖ C}

/-- Construct the complete bundled quasi-inverse through the public API. -/
noncomputable def complete (hF : F.IsBiequivalence) : F.QuasiInverse :=
  hF.chosenQuasiInverse

/-- The bundled inverse is exactly the already chosen inverse pseudofunctor. -/
theorem inverse_eq (hF : F.IsBiequivalence) :
    (complete hF).inverse = inversePseudofunctor hF :=
  hF.chosenQuasiInverse_inverse

/-- The bundled inverse exposes the actual chosen Hom functor, not merely an
equivalent categorical functor. -/
theorem inverse_mapFunctor (hF : F.IsBiequivalence) (c d : C) :
    (complete hF).inverse.toPrelaxFunctor.mapFunctor c d =
      inverseHomFunctor hF c d := by
  change (inversePseudofunctor hF).toPrelaxFunctor.mapFunctor c d =
    inverseHomFunctor hF c d
  exact inversePseudofunctor_mapFunctor hF c d

/-- Whole forward unit-equivalence characteristic. -/
theorem unitEquiv_eq (hF : F.IsBiequivalence) :
    (complete hF).unitEquiv = hF.inverseUnitEquivalence :=
  hF.chosenQuasiInverse_unitEquiv

/-- Whole forward counit-equivalence characteristic. -/
theorem counitEquiv_eq (hF : F.IsBiequivalence) :
    (complete hF).counitEquiv = hF.inverseCounitEquivalence :=
  hF.chosenQuasiInverse_counitEquiv

/-- The forward unit comparison retains the actual chosen object cell. -/
theorem unit_app (hF : F.IsBiequivalence) (b : B) :
    (complete hF).unitEquiv.hom.app b =
      (unitPointEquivalence hF b).hom := by
  rw [unitEquiv_eq]
  exact inverseUnitEquivalence_app hF b

/-- The forward counit comparison retains the actual chosen object cell. -/
theorem counit_app (hF : F.IsBiequivalence) (c : C) :
    (complete hF).counitEquiv.hom.app c =
      (objObjPreimageEquivalence hF c).hom := by
  rw [counitEquiv_eq]
  exact inverseCounitEquivalence_app hF c

/-- The whole forward unit naturality Iso is the checked chosen comparison. -/
theorem unit_naturality (hF : F.IsBiequivalence)
    {b₀ b₁ : B} (f : b₀ ⟶ b₁) :
    (complete hF).unitEquiv.hom.naturality f =
      unitNaturalityIso hF f := by
  change (inverseUnitStrongTrans hF).naturality f = unitNaturalityIso hF f
  exact inverseUnitStrongTrans_naturality hF f

/-- The whole forward counit naturality Iso is the checked five-stage chosen
comparison. -/
theorem counit_naturality (hF : F.IsBiequivalence)
    {c d : C} (f : c ⟶ d) :
    (complete hF).counitEquiv.hom.naturality f =
      inverseCounitNaturalityIso hF f := by
  change (inverseCounitStrongTrans hF).naturality f = inverseCounitNaturalityIso hF f
  exact inverseCounitStrongTrans_naturality hF f

/-- The chosen record supplies the forward existence implication. -/
theorem hasQuasiInverse (hF : F.IsBiequivalence) : F.HasQuasiInverse :=
  hF.hasQuasiInverse

/-- Public characterization client. -/
theorem characterization (F : B ⥤ᵖ C) :
    F.IsBiequivalence ↔ F.HasQuasiInverse :=
  isBiequivalence_iff_hasQuasiInverse F

/-- Forward use of the characterization. -/
theorem forward (hF : F.IsBiequivalence) : F.HasQuasiInverse :=
  (characterization F).mp hF

/-- Converse use of the characterization delegates to the pre-existing
QuasiInverse-to-biequivalence theorem. -/
theorem converse (hQ : F.HasQuasiInverse) : F.IsBiequivalence :=
  (characterization F).mpr hQ

end CategoryTheory.Pseudofunctor.QuasiInversePublicClients

#check CategoryTheory.Pseudofunctor.QuasiInversePublicClients.complete
#print axioms CategoryTheory.Pseudofunctor.QuasiInversePublicClients.complete
#check CategoryTheory.Pseudofunctor.QuasiInversePublicClients.inverse_eq
#print axioms CategoryTheory.Pseudofunctor.QuasiInversePublicClients.inverse_eq
#check CategoryTheory.Pseudofunctor.QuasiInversePublicClients.inverse_mapFunctor
#print axioms CategoryTheory.Pseudofunctor.QuasiInversePublicClients.inverse_mapFunctor
#check CategoryTheory.Pseudofunctor.QuasiInversePublicClients.unitEquiv_eq
#print axioms CategoryTheory.Pseudofunctor.QuasiInversePublicClients.unitEquiv_eq
#check CategoryTheory.Pseudofunctor.QuasiInversePublicClients.counitEquiv_eq
#print axioms CategoryTheory.Pseudofunctor.QuasiInversePublicClients.counitEquiv_eq
#check CategoryTheory.Pseudofunctor.QuasiInversePublicClients.unit_app
#print axioms CategoryTheory.Pseudofunctor.QuasiInversePublicClients.unit_app
#check CategoryTheory.Pseudofunctor.QuasiInversePublicClients.counit_app
#print axioms CategoryTheory.Pseudofunctor.QuasiInversePublicClients.counit_app
#check CategoryTheory.Pseudofunctor.QuasiInversePublicClients.unit_naturality
#print axioms CategoryTheory.Pseudofunctor.QuasiInversePublicClients.unit_naturality
#check CategoryTheory.Pseudofunctor.QuasiInversePublicClients.counit_naturality
#print axioms CategoryTheory.Pseudofunctor.QuasiInversePublicClients.counit_naturality
#check CategoryTheory.Pseudofunctor.QuasiInversePublicClients.hasQuasiInverse
#print axioms CategoryTheory.Pseudofunctor.QuasiInversePublicClients.hasQuasiInverse
#check CategoryTheory.Pseudofunctor.QuasiInversePublicClients.characterization
#print axioms CategoryTheory.Pseudofunctor.QuasiInversePublicClients.characterization
#check CategoryTheory.Pseudofunctor.QuasiInversePublicClients.forward
#print axioms CategoryTheory.Pseudofunctor.QuasiInversePublicClients.forward
#check CategoryTheory.Pseudofunctor.QuasiInversePublicClients.converse
#print axioms CategoryTheory.Pseudofunctor.QuasiInversePublicClients.converse
run_cmd Lean.Elab.Command.liftCoreM do
  let declarations := #[
    ``CategoryTheory.Pseudofunctor.QuasiInversePublicClients.complete,
    ``CategoryTheory.Pseudofunctor.QuasiInversePublicClients.inverse_eq,
    ``CategoryTheory.Pseudofunctor.QuasiInversePublicClients.inverse_mapFunctor,
    ``CategoryTheory.Pseudofunctor.QuasiInversePublicClients.unitEquiv_eq,
    ``CategoryTheory.Pseudofunctor.QuasiInversePublicClients.counitEquiv_eq,
    ``CategoryTheory.Pseudofunctor.QuasiInversePublicClients.unit_app,
    ``CategoryTheory.Pseudofunctor.QuasiInversePublicClients.counit_app,
    ``CategoryTheory.Pseudofunctor.QuasiInversePublicClients.unit_naturality,
    ``CategoryTheory.Pseudofunctor.QuasiInversePublicClients.counit_naturality,
    ``CategoryTheory.Pseudofunctor.QuasiInversePublicClients.hasQuasiInverse,
    ``CategoryTheory.Pseudofunctor.QuasiInversePublicClients.characterization,
    ``CategoryTheory.Pseudofunctor.QuasiInversePublicClients.forward,
    ``CategoryTheory.Pseudofunctor.QuasiInversePublicClients.converse]
  if declarations.size != 13 || declarations.toList.eraseDups.length != 13 then
    throwError "quasi-inverse client inventory must have thirteen distinct names"
  for declarationName in declarations do
    let axioms ← Lean.collectAxioms declarationName
    for axiomName in axioms do
      if ![``propext, ``Classical.choice, ``Quot.sound].contains axiomName then
        throwError "unexpected axiom {axiomName} in {declarationName}"
  let linters ← Batteries.Tactic.Lint.getChecks true (some [`unusedArguments]) none
  let results ← Batteries.Tactic.Lint.lintCore declarations linters
  for (_, findings) in results do
    if !findings.isEmpty then
      throwError "{← Batteries.Tactic.Lint.printWarnings findings}"
  Lean.logInfo m!"permitted axioms and unusedArguments: thirteen quasi-inverse clients passed"
