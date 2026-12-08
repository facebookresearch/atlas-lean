/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.PerceivedColimit
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-!
# Tests for perceived colimits

The coequalizer identifying the second components of pairs of booleans has point `Bool`
and legs given by the identity and first projection. Its explicit universal property tests
perception of an actual colimit. Compatible families at arbitrary stages extend uniquely
by their value at the first object, independently testing the extension characterization.
The comparison map is proved bijective using the projections of the limit in `Type`,
then used to recover perception. The stage-conjoining family tests extension and uniqueness
at the stage `Bool`, and the constant cocone with point `PUnit` supplies a boundary check.

Source: A. Kock, *Synthetic Differential Geometry*, second edition, London Mathematical
Society Lecture Note Series 333, Cambridge University Press, 2006, Appendix D, opening
definition and example (D.1).
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.ConcreteCategory
open MathlibExt.Geometry.PerceivedColimitWanted

namespace MathlibExtTest.Geometry.PerceivedColimit

/-- The parallel pair pairing a boolean with `true` and with `false`. -/
private abbrev testDiagram : WalkingParallelPair ⥤ Type :=
  parallelPair (TypeCat.ofHom (fun b : Bool => (b, true)))
    (TypeCat.ofHom (fun b : Bool => (b, false)))

/-- The cocone projecting away the second component. -/
private abbrev testCocone : Cocone testDiagram where
  pt := Bool
  ι :=
    { app := fun j => match j with
        | .zero => TypeCat.ofHom (fun b : Bool => b)
        | .one => TypeCat.ofHom (fun x : Bool × Bool => x.1)
      naturality := by intro i j f; cases f <;> rfl }

/-- The first projection is the coequalizer of the parallel pair. -/
private def testIsColimit : IsColimit testCocone where
  desc s := TypeCat.ofHom (fun b => s.ι.app .one (b, true))
  fac s j := by
    cases j
    · ext b
      exact congr_hom (CC := fun X => X) (s.w WalkingParallelPairHom.left) b
    · ext ⟨b, t⟩
      cases t
      · exact (congr_hom (CC := fun X => X) (s.w WalkingParallelPairHom.left) b).trans
          (congr_hom (CC := fun X => X) (s.w WalkingParallelPairHom.right) b).symm
      · rfl
  uniq s m h := by
    ext b
    exact congr_hom (CC := fun X => X) (h .one) (b, true)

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
    ⟨testIsColimit⟩

example : IsIso (limit.lift (exponentialDiagram Bool testDiagram)
    (restrictionCone Bool testCocone)) :=
  (perceivesColimit_characterizations Bool testDiagram testCocone).2.1.mp
    ((perceivesColimit_characterizations Bool testDiagram testCocone).2.2
      ⟨testIsColimit⟩)

example : ∃! g : Bool ⊗ testCocone.pt ⟶ Bool,
    ∀ j, Bool ◁ testCocone.ι.app j ≫ g = testFam j :=
  (perceivesColimit_characterizations Bool testDiagram testCocone).1.mp
    ((perceivesColimit_characterizations Bool testDiagram testCocone).2.2
      ⟨testIsColimit⟩) Bool testFam testCompat

example (g₁ g₂ : Bool ⊗ testCocone.pt ⟶ Bool)
    (h₁ : ∀ j, Bool ◁ testCocone.ι.app j ≫ g₁ = testFam j)
    (h₂ : ∀ j, Bool ◁ testCocone.ι.app j ≫ g₂ = testFam j) : g₁ = g₂ :=
  ((perceivesColimit_characterizations Bool testDiagram testCocone).1.mp
    ((perceivesColimit_characterizations Bool testDiagram testCocone).2.2
      ⟨testIsColimit⟩) Bool testFam testCompat).unique h₁ h₂

/-- A compatible family is determined by its value at the first object. -/
private theorem testUniqueExtension (S : Type _) (p : ∀ j, S ⊗ testDiagram.obj j ⟶ Bool)
    (hcompat : ∀ i j (f : i ⟶ j), S ◁ testDiagram.map f ≫ p j = p i) :
    ∃! g : S ⊗ testCocone.pt ⟶ Bool, ∀ j, S ◁ testCocone.ι.app j ≫ g = p j := by
  refine ⟨TypeCat.ofHom (fun x => p .zero x), ?_, ?_⟩
  · intro j
    cases j
    · rfl
    · ext ⟨s, b, t⟩
      cases t
      · exact (congr_hom (CC := fun X => X)
          (hcompat .zero .one WalkingParallelPairHom.right) (s, b)).symm
      · exact (congr_hom (CC := fun X => X)
          (hcompat .zero .one WalkingParallelPairHom.left) (s, b)).symm
  · intro g hg
    ext x
    exact congr_hom (CC := fun X => X) (hg .zero) x

/-- The comparison map is bijective, since a compatible section is determined at `zero`. -/
private theorem testComparisonIso : IsIso (limit.lift (exponentialDiagram Bool testDiagram)
    (restrictionCone Bool testCocone)) := by
  apply (isIso_iff_bijective _).mpr
  constructor
  · intro q r h
    have hzero := congrArg (limit.π (exponentialDiagram Bool testDiagram)
      (Opposite.op WalkingParallelPair.zero)) h
    change (restrictionCone Bool testCocone).π.app
      (Opposite.op WalkingParallelPair.zero) q =
        (restrictionCone Bool testCocone).π.app (Opposite.op WalkingParallelPair.zero) r
    simpa only [limit.lift_π_apply] using hzero
  · intro x
    let q : Bool ⟶ Bool := limit.π (exponentialDiagram Bool testDiagram)
      (Opposite.op WalkingParallelPair.zero) x
    refine ⟨q, ?_⟩
    apply Types.limit_ext
    intro j
    refine (congr_hom (CC := fun X => X)
      (limit.lift_π (restrictionCone Bool testCocone) j)
      (q : (restrictionCone Bool testCocone).pt)).trans ?_
    cases j with
    | op j =>
      cases j
      · rfl
      · change TypeCat.ofHom (fun y : Bool × Bool => q y.1) =
          (limit.π (exponentialDiagram Bool testDiagram)
            (Opposite.op WalkingParallelPair.one) x : Bool × Bool ⟶ Bool)
        ext ⟨b, t⟩
        cases t
        · exact (congr_hom (CC := fun X => X) (limit.w_apply (exponentialDiagram Bool testDiagram)
            (Quiver.Hom.op (WalkingParallelPairHom.right :
              WalkingParallelPair.zero ⟶ WalkingParallelPair.one)) x) b).symm
        · exact (congr_hom (CC := fun X => X) (limit.w_apply (exponentialDiagram Bool testDiagram)
            (Quiver.Hom.op (WalkingParallelPairHom.left :
              WalkingParallelPair.zero ⟶ WalkingParallelPair.one)) x) b).symm

example : PerceivesColimit Bool testCocone :=
  (perceivesColimit_characterizations Bool testDiagram testCocone).1.mpr
    (fun S p hcompat => testUniqueExtension S p hcompat)

example : PerceivesColimit Bool testCocone :=
  (perceivesColimit_characterizations Bool testDiagram testCocone).2.1.mpr testComparisonIso

example : PerceivesColimit PUnit punitCocone :=
  (perceivesColimit_characterizations PUnit testDiagram punitCocone).1.mpr
    (fun _ _ _ =>
      ⟨Types.isTerminalPUnit.from _, fun _ =>
        Types.isTerminalPUnit.hom_ext _ _,
        fun _ _ => Types.isTerminalPUnit.hom_ext _ _⟩)

end MathlibExtTest.Geometry.PerceivedColimit
