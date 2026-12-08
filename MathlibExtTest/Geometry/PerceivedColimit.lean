/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.PerceivedColimit
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Tests for perceived colimits

The coequalizer identifying the second components of pairs of booleans is perceived by
`Bool`: the colimit cocone gives a perceived colimit, the comparison map to the chosen
limit is an isomorphism, and compatible families at the stage `Bool` extend uniquely.
Perception of the coequalizer also follows back from the unique stage extensions built
from its colimit property and from the concretely proved comparison isomorphism. The
constant cocone with point `PUnit` is perceived through unique stage extension, and
perception follows back from the comparison isomorphism, as boundary checks.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open MathlibExt.Geometry.PerceivedColimitWanted

namespace MathlibExtTest.Geometry.PerceivedColimit

/-- The parallel pair pairing a boolean with `true` and with `false`. -/
private abbrev testDiagram : WalkingParallelPair ⥤ Type :=
  parallelPair (TypeCat.ofHom (fun b : Bool => (b, true)))
    (TypeCat.ofHom (fun b : Bool => (b, false)))

/-- Its coequalizer cocone. -/
private noncomputable abbrev testCocone : Cocone testDiagram := colimit.cocone testDiagram

/-- The family conjoining the stage with the first component at each object. -/
private abbrev testFam : ∀ j : WalkingParallelPair, (Bool ⊗ testDiagram.obj j) ⟶ Bool
  | .zero => TypeCat.ofHom (fun x : Bool × Bool => x.1 && x.2)
  | .one => TypeCat.ofHom (fun x : Bool × Bool × Bool => x.1 && x.2.1)

/-- The stage-conjoining family is compatible. -/
private theorem testCompat : ∀ (i j : WalkingParallelPair) (f : i ⟶ j),
    Bool ◁ testDiagram.map f ≫ testFam j = testFam i := by
  intro i j f
  cases f <;> rfl

/-- The constant cocone with point `PUnit`. -/
private abbrev punitCocone : Cocone testDiagram where
  pt := PUnit
  ι :=
    { app := fun _ => TypeCat.ofHom (fun _ => PUnit.unit)
      naturality := by intro i j f; cases f <;> rfl }

example : PerceivesColimit Bool testCocone :=
  (perceivesColimit_characterizations Bool testDiagram testCocone).2.2
    ⟨colimit.isColimit testDiagram⟩

example : IsIso (limit.lift (exponentialDiagram Bool testDiagram)
    (restrictionCone Bool testCocone)) :=
  (perceivesColimit_characterizations Bool testDiagram testCocone).2.1.mp
    ((perceivesColimit_characterizations Bool testDiagram testCocone).2.2
      ⟨colimit.isColimit testDiagram⟩)

example : ∃! g : Bool ⊗ testCocone.pt ⟶ Bool,
    ∀ j, Bool ◁ testCocone.ι.app j ≫ g = testFam j :=
  (perceivesColimit_characterizations Bool testDiagram testCocone).1.mp
    ((perceivesColimit_characterizations Bool testDiagram testCocone).2.2
      ⟨colimit.isColimit testDiagram⟩) Bool testFam testCompat

example (g₁ g₂ : Bool ⊗ testCocone.pt ⟶ Bool)
    (h₁ : ∀ j, Bool ◁ testCocone.ι.app j ≫ g₁ = testFam j)
    (h₂ : ∀ j, Bool ◁ testCocone.ι.app j ≫ g₂ = testFam j) : g₁ = g₂ :=
  ((perceivesColimit_characterizations Bool testDiagram testCocone).1.mp
    ((perceivesColimit_characterizations Bool testDiagram testCocone).2.2
      ⟨colimit.isColimit testDiagram⟩) Bool testFam testCompat).unique h₁ h₂

/-- Every compatible family over the coequalizer extends uniquely, by its colimit property. -/
private theorem testUniqueExtension (S : Type _) (p : ∀ j, S ⊗ testDiagram.obj j ⟶ Bool)
    (hcompat : ∀ i j (f : i ⟶ j), S ◁ testDiagram.map f ≫ p j = p i) :
    ∃! g : S ⊗ testCocone.pt ⟶ Bool, ∀ j, S ◁ testCocone.ι.app j ≫ g = p j := by
  have t := isColimitOfPreserves (tensorLeft S) (colimit.isColimit testDiagram)
  let pc : Cocone (testDiagram ⋙ tensorLeft S) :=
    { pt := Bool
      ι :=
        { app := p
          naturality := by
            intro i j f
            change S ◁ testDiagram.map f ≫ p j = p i ≫ 𝟙 Bool
            rw [Category.comp_id]
            exact hcompat i j f } }
  refine ⟨t.desc pc, fun j => t.fac pc j, fun g hg => t.uniq pc g (fun j => hg j)⟩

example : PerceivesColimit Bool testCocone :=
  (perceivesColimit_characterizations Bool testDiagram testCocone).1.mpr
    (fun S p hcompat => testUniqueExtension S p hcompat)

example : PerceivesColimit Bool testCocone :=
  (perceivesColimit_characterizations Bool testDiagram testCocone).2.1.mpr
    ((perceivesColimit_characterizations Bool testDiagram testCocone).2.1.mp
      ((perceivesColimit_characterizations Bool testDiagram testCocone).2.2
        ⟨colimit.isColimit testDiagram⟩))

example : PerceivesColimit PUnit punitCocone :=
  (perceivesColimit_characterizations PUnit testDiagram punitCocone).1.mpr
    (fun _ _ _ =>
      ⟨Types.isTerminalPUnit.from _, fun _ =>
        Types.isTerminalPUnit.hom_ext _ _,
        fun _ _ => Types.isTerminalPUnit.hom_ext _ _⟩)

example (hIso : IsIso (limit.lift (exponentialDiagram PUnit testDiagram)
    (restrictionCone PUnit punitCocone))) :
    PerceivesColimit PUnit punitCocone :=
  (perceivesColimit_characterizations PUnit testDiagram punitCocone).2.1.mpr hIso

end MathlibExtTest.Geometry.PerceivedColimit
