/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitDegree
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Retract
public import MathlibExt.Algebra.Homology.HomotopyLifting

/-!
# Relative lifting from split complexes

Let `K` be a complex of any shape in an abelian category. A generalized-inverse
splitting and projective terms let maps from `K` lift
through a chain map that is epic on every term and every cycle object.

Homology is a strict retract of its projective term through the actual
homology inclusion and projection, so its projectivity is derived.
The homology part lifts through the actual cycle map. The homotopy from the
identity to the homology projection and inclusion lifts through the term maps.
The existing null-homotopic projective lift supplies the remaining part. No
projectivity of `K` as an object of the category of complexes is asserted.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v uI

namespace HomologicalComplex.Splitting

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type uI} {c : ComplexShape I}
  {K L M : HomologicalComplex C c} (s : HomologicalComplex.Splitting K)
  [∀ i : I, Projective (K.X i)]
  (f : L ⟶ M) [∀ i : I, Epi (f.f i)] [∀ i : I, Epi (cyclesMap f i)]
  (a : K ⟶ M)

private def projectiveHomology (s : HomologicalComplex.Splitting K) (i : I)
    [Projective (K.X i)] :
    Projective (K.homology i) := by
  let t : Retract (K.homology i) (K.X i) :=
    { i := s.homologyInclusion.f i
      r := s.homologyProjection.f i
      retract := by
        simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
          congrArg (fun f : homologyZeroComplex K ⟶ homologyZeroComplex K => f.f i)
            s.homologyInclusion_homologyProjection }
  exact t.projective

private def liftHomologyMap : homologyZeroComplex K ⟶ L := by
  letI : ∀ i : I, Projective (K.homology i) := fun i => s.projectiveHomology i
  exact
    { f := fun i => Projective.factorThru
        (s.homologyCycleSection i ≫ cyclesMap a i) (cyclesMap f i) ≫ L.iCycles i
      comm' := by
        intro i j _
        dsimp only [homologyZeroComplex]
        simp only [Category.assoc, L.iCycles_d, comp_zero, zero_comp] }

private theorem liftHomologyMap_comp :
    s.liftHomologyMap f a ≫ f = s.homologyInclusion ≫ a := by
  letI : ∀ i : I, Projective (K.homology i) := fun i => s.projectiveHomology i
  ext i
  change (Projective.factorThru
      (s.homologyCycleSection i ≫ cyclesMap a i) (cyclesMap f i) ≫ L.iCycles i) ≫
        f.f i = s.homologyInclusionComponent i ≫ a.f i
  calc
    _ = Projective.factorThru (s.homologyCycleSection i ≫ cyclesMap a i)
        (cyclesMap f i) ≫ cyclesMap f i ≫ M.iCycles i := by
      rw [Category.assoc, ← cyclesMap_i f i]
    _ = s.homologyCycleSection i ≫ cyclesMap a i ≫ M.iCycles i := by
      rw [← Category.assoc, Projective.factorThru_comp]
      simp only [Category.assoc]
    _ = s.homologyInclusionComponent i ≫ a.f i := by
      rw [cyclesMap_i a i, ← Category.assoc, s.homologyCycleSection_iCycles i]

private def residualHomotopy :
    Homotopy (a - (s.homologyProjection ≫ s.homologyInclusion) ≫ a) 0 :=
  Homotopy.equivSubZero.toFun
    ((Homotopy.ofEq (Category.id_comp a).symm).trans
      (s.homotopyIdHomologyProjectionInclusion.compRight a))

/-- A map from the split complex lifts through the given term and cycle
epimorphisms, using its actual homology inclusion and the existing
null-homotopic projective lift. -/
def liftMap : K ⟶ L := by
  letI : Epi f := HomologicalComplex.epi_of_epi_f f (fun i => inferInstance)
  exact (s.residualHomotopy a).projectiveLift f +
    s.homologyProjection ≫ s.liftHomologyMap f a

/-- The constructed map factors the original map through the actual given
chain map, at every degree and as a morphism of complexes. -/
@[reassoc]
theorem liftMap_comp : s.liftMap f a ≫ f = a := by
  letI : Epi f := HomologicalComplex.epi_of_epi_f f (fun i => inferInstance)
  have hh : (s.homologyProjection ≫ s.liftHomologyMap f a) ≫ f =
      (s.homologyProjection ≫ s.homologyInclusion) ≫ a := by
    simpa only [Category.assoc] using
      congrArg (fun z => s.homologyProjection ≫ z) (s.liftHomologyMap_comp f a)
  change ((s.residualHomotopy a).projectiveLift f +
    s.homologyProjection ≫ s.liftHomologyMap f a) ≫ f = a
  rw [Preadditive.add_comp, (s.residualHomotopy a).projectiveLift_comp f, hh,
    sub_add_cancel]

end HomologicalComplex.Splitting
