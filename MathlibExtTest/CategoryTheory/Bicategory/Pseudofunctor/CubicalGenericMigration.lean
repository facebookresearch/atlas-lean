/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.CompositorNaturality
import all MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.CompositorNaturality
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.CompositorTriplePasting
import all MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.CompositorTriplePasting
public import MathlibExt.CategoryTheory.Iso.ThreeComparisons
import all MathlibExt.CategoryTheory.Iso.ThreeComparisons
public import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.PseudofunctorNaturality
public import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.PseudofunctorAssociativity
public import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.PseudofunctorAssociativityTransport
public import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.ComparisonComposition
import Batteries.Tactic.Lint

/-! Generic compositor/Iso proofs have sole neutral owners and preserve all former public names. -/

section OriginalPseudofunctorNames
open CategoryTheory Category Bicategory
universe wD vD uD wE vE uE
variable {D : Type uD} [Bicategory.{wD, vD} D]
  {E : Type uE} [Bicategory.{wE, vE} E] (P : Pseudofunctor D E)
example {a b c : D} {f f' : a ⟶ b} {g g' : b ⟶ c}
    (alpha : f ⟶ f') (beta : g ⟶ g') :
    P.map₂ ((alpha ▷ g) ≫ (f' ◁ beta)) ≫ (P.mapComp f' g').hom =
      (P.mapComp f g).hom ≫ (P.map₂ alpha ▷ P.map g) ≫
        (P.map f' ◁ P.map₂ beta) := P.mapComp_naturality_both alpha beta
example {a b c : D} {f f' : a ⟶ b} {g g' : b ⟶ c}
    (alpha : f ⟶ f') (beta : g ⟶ g') (p p' : a ⟶ c)
    (hs : f ≫ g = p) (hs' : f' ≫ g' = p') :
    P.map₂ (eqToHom hs.symm ≫ ((alpha ▷ g) ≫ (f' ◁ beta)) ≫ eqToHom hs') ≫
        (P.mapComp' f' g' p' hs').hom =
      (P.mapComp' f g p hs).hom ≫ (P.map₂ alpha ▷ P.map g) ≫
        (P.map f' ◁ P.map₂ beta) := P.mapComp'_naturality_both alpha beta p p' hs hs'
variable [Bicategory.Strict D]
example {a b c d : D} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (t : a ⟶ d) (hsL : (f ≫ g) ≫ h = t) (hsR : f ≫ (g ≫ h) = t) :
    P.tripleComparisonLeft f g h t hsL = P.tripleComparisonRight f g h t hsR :=
  P.tripleComparison_eq f g h t hsL hsR
example {a b c d : D} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (mL : a ⟶ c) (mR : b ⟶ d) (t : a ⟶ d)
    (hmL : f ≫ g = mL) (hmR : g ≫ h = mR)
    (htL : mL ≫ h = t) (htR : f ≫ mR = t) :
    P.mapComp' mL h t htL ≪≫ whiskerRightIso (P.mapComp' f g mL hmL) (P.map h) =
      P.mapComp' f mR t htR ≪≫ whiskerLeftIso (P.map f) (P.mapComp' g h mR hmR) ≪≫
        (α_ (P.map f) (P.map g) (P.map h)).symm :=
  P.adjustedTripleComparison_eq f g h mL mR t hmL hmR htL htR
end OriginalPseudofunctorNames
section OriginalCategoryComparisonName
open CategoryTheory Category
universe v u
example {D : Type u} [Category.{v} D] {x y z y' w w' z' z'' m n : D}
    (B : x ≅ y) (A : x ≅ z) (S : y ≅ y') (T : z ≅ z')
    (O : x ≅ m) (P : m ≅ y') (Q : m ≅ w)
    (O' : x ≅ n) (P' : n ≅ w') (Q' : n ≅ z'')
    (alpha : w ≅ w') (beta : z' ≅ z'')
    (hB : B ≪≫ S = O ≪≫ P) (hM : O ≪≫ Q = O' ≪≫ P' ≪≫ alpha.symm)
    (hA : A ≪≫ T = O' ≪≫ Q' ≪≫ beta.symm) :
    B.symm ≪≫ A =
      S ≪≫ P.symm ≪≫ Q ≪≫ alpha ≪≫ P'.symm ≪≫ Q' ≪≫ beta.symm ≪≫ T.symm :=
  Iso.threeComparisons_comp B A S T O P Q O' P' Q' alpha beta hB hM hA
end OriginalCategoryComparisonName

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← Lean.getEnv
  let entries : Array (Lean.Name × Array Lean.Name) := #[
    (Lean.Name.str
      `MathlibExt.CategoryTheory.Bicategory.Pseudofunctor
      "CompositorNaturality",
      #[`CategoryTheory.Pseudofunctor.mapComp_naturality_both,
        `CategoryTheory.Pseudofunctor.mapComp'_naturality_both,
        `CategoryTheory.Pseudofunctor.mapComp_iso_naturality]),
    (Lean.Name.str
      `MathlibExt.CategoryTheory.Bicategory.Pseudofunctor
      "CompositorTriplePasting",
      #[`CategoryTheory.Pseudofunctor.tripleComparisonLeft,
        `CategoryTheory.Pseudofunctor.tripleComparisonRight,
        `CategoryTheory.Pseudofunctor.tripleComparison_eq,
        `CategoryTheory.Pseudofunctor.adjustedTripleComparisonLeft_eq,
        `CategoryTheory.Pseudofunctor.adjustedTripleComparisonRight_eq,
        `CategoryTheory.Pseudofunctor.adjustedTripleComparison_eq]),
    (Lean.Name.str
      `MathlibExt.CategoryTheory.Iso
      "ThreeComparisons",
      #[`CategoryTheory.Iso.threeComparisons_comp])]
  let checks ← Batteries.Tactic.Lint.getChecks true (some [`unusedArguments]) none
  if checks.size != 1 then throwError "Unused-argument check unavailable"
  for (owner, names) in entries do
    let some idx := env.getModuleIdx? owner | throwError "Missing passing owner {owner}"
    let bodies := env.constants.toList.filter (fun (name, _) =>
      env.getModuleIdxFor? name == some idx)
    for user in names do
      let some (name, info) := bodies.find? (fun (name, _) =>
        Lean.privateToUserName name == user) |
        throwError "Missing actual body {user} in {owner}"
      if info.type.hasSorry || info.isUnsafe || info.isPartial then
        throwError "Invalid actual type or safety {name}"
      match info with
      | .defnInfo d => if d.value.hasSorry then throwError "Sorry in value {name}"
      | .thmInfo t => if t.value.hasSorry then throwError "Sorry in proof {name}"
      | _ => throwError "Actual body unavailable {name}"
      for ax in (← Lean.collectAxioms name) do
        if ![``propext, ``Classical.choice, ``Quot.sound].contains ax then
          throwError "Nonstandard axiom {name}: {ax}"
      if Lean.Linter.isDeprecated env name ||
          !(← Batteries.Tactic.Lint.shouldBeLinted `unusedArguments name) then
        throwError "Unused-argument check would skip {name}"
      let results ← Batteries.Tactic.Lint.lintCore #[name] checks
      if results.size != 1 then throwError "Missing unused-argument result {name}"
      for (check, findings) in results do
        if check.name != `unusedArguments || !findings.isEmpty then
          throwError "Unused arguments {name}: {findings.size}"
    Lean.logInfo m!"{owner}: {names.size} actual original bodies/types safe, Std3, noSkip, unused0"
