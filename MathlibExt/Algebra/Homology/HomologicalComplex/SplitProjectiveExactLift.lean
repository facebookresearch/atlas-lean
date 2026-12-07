/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitProjectiveComparisonLift
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution

/-!
# Strict projective lifting through a CE-exact sequence of complexes

For a short complex of complexes, exactness on terms and horizontal cycles
lets a split projective complex lift any morphism killed by the next map.
The homology part lifts through the exact cycle sequences. The complementary
null-homotopy lifts through the exact term sequences. The resulting morphism
is a strict chain map and has the original composition equation.

This adapts the native projective-resolution lifting step to CE projective
rows. It constructs maps from exact resolution data, without a kernel-model
isomorphism or an outcome comparison hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

open CategoryTheory CategoryTheory.Limits
open scoped Classical

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type w} {c : ComplexShape I}

private def zeroDifferentialCycle
    {Z M : HomologicalComplex C c} (hZ : ∀ i j, Z.d i j = 0)
    (f : Z ⟶ M) (i : I) : Z.X i ⟶ M.cycles i :=
  M.liftCycles (f.f i) (c.next i) rfl (by rw [f.comm, hZ, Category.zero_comp])

private theorem zeroDifferentialCycle_next_zero
    (S : ShortComplex (HomologicalComplex C c))
    {Z : HomologicalComplex C c} (hZ : ∀ i j, Z.d i j = 0)
    (f : Z ⟶ S.X₂) (hf : f ≫ S.g = 0) (i : I) :
    zeroDifferentialCycle hZ f i ≫ cyclesMap S.g i = 0 := by
  apply zero_of_comp_mono (S.X₃.iCycles i)
  rw [Category.assoc, cyclesMap_i, ← Category.assoc]
  dsimp only [zeroDifferentialCycle]
  rw [liftCycles_i]
  simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using
    congrArg (fun g => g.f i) hf

/-- Lift a closed map from a zero-differential projective complex using the actual exact cycle sequence. -/
def liftZeroDifferentialThroughExactCycles
    (S : ShortComplex (HomologicalComplex C c))
    (hCy : ∀ i : I, (S.map (cyclesFunctor C c i)).Exact)
    {Z : HomologicalComplex C c} (hZ : ∀ i j, Z.d i j = 0)
    [∀ i, Projective (Z.X i)] (f : Z ⟶ S.X₂) (hf : f ≫ S.g = 0) : Z ⟶ S.X₁ where
  f i := (hCy i).liftFromProjective (zeroDifferentialCycle hZ f i)
    (zeroDifferentialCycle_next_zero S hZ f hf i) ≫ S.X₁.iCycles i
  comm' i j hij := by
    rw [Category.assoc, S.X₁.iCycles_d, Category.comp_zero, hZ, Category.zero_comp]

/-- The cycle lift has the literal original composition with the first map. -/
@[reassoc]
theorem liftZeroDifferentialThroughExactCycles_comp
    (S : ShortComplex (HomologicalComplex C c))
    (hCy : ∀ i : I, (S.map (cyclesFunctor C c i)).Exact)
    {Z : HomologicalComplex C c} (hZ : ∀ i j, Z.d i j = 0)
    [∀ i, Projective (Z.X i)] (f : Z ⟶ S.X₂) (hf : f ≫ S.g = 0) :
    liftZeroDifferentialThroughExactCycles S hCy hZ f hf ≫ S.f = f := by
  ext i
  simp only [liftZeroDifferentialThroughExactCycles, HomologicalComplex.comp_f, Category.assoc]
  rw [← cyclesMap_i, ← Category.assoc, ShortComplex.Exact.liftFromProjective_comp]
  dsimp only [zeroDifferentialCycle]
  rw [liftCycles_i]

/-- The strict CE lifting step from an actual split projective source complex. -/
def liftFromSplitProjectiveExact
    (S : ShortComplex (HomologicalComplex C c))
    (hTerm : ∀ i : I, (S.map (eval C c i)).Exact)
    (hCy : ∀ i : I, (S.map (cyclesFunctor C c i)).Exact)
    {K : HomologicalComplex C c} (s : Splitting K)
    [∀ i, Projective (K.X i)] [∀ i, Projective (K.homology i)]
    (f : K ⟶ S.X₂) (hf : f ≫ S.g = 0) : K ⟶ S.X₁ :=
  s.homologyProjection ≫
    liftZeroDifferentialThroughExactCycles S hCy (homologyZeroComplex_d K)
      (s.homologyInclusion ≫ f) (by rw [Category.assoc, hf, Category.comp_zero]) +
    Homotopy.nullHomotopicMap (fun i j => (hTerm j).liftFromProjective
      (((s.homotopyIdHomologyProjectionInclusion).compRight f).hom i j) (by
        change s.normalize.hom i j ≫ f.f j ≫ S.g.f j = 0
        rw [Category.assoc]
        have hfj : f.f j ≫ S.g.f j = 0 := by
          simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using
            congrArg (fun g => g.f j) hf
        rw [hfj, Category.comp_zero]))

/-- The new lifting step satisfies the equation used by native resolution-map induction. -/
@[reassoc]
theorem liftFromSplitProjectiveExact_comp
    (S : ShortComplex (HomologicalComplex C c))
    (hTerm : ∀ i : I, (S.map (eval C c i)).Exact)
    (hCy : ∀ i : I, (S.map (cyclesFunctor C c i)).Exact)
    {K : HomologicalComplex C c} (s : Splitting K)
    [∀ i, Projective (K.X i)] [∀ i, Projective (K.homology i)]
    (f : K ⟶ S.X₂) (hf : f ≫ S.g = 0) :
    liftFromSplitProjectiveExact S hTerm hCy s f hf ≫ S.f = f := by
  dsimp only [liftFromSplitProjectiveExact]
  rw [Preadditive.add_comp, Category.assoc, liftZeroDifferentialThroughExactCycles_comp,
    Homotopy.nullHomotopicMap_comp]
  have hfamilies :
      (fun i j => (hTerm j).liftFromProjective
        (((s.homotopyIdHomologyProjectionInclusion).compRight f).hom i j) (by
          change s.normalize.hom i j ≫ f.f j ≫ S.g.f j = 0
          rw [Category.assoc]
          have hfj : f.f j ≫ S.g.f j = 0 := by
            simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using
              congrArg (fun g => g.f j) hf
          rw [hfj, Category.comp_zero]) ≫ S.f.f j) =
      ((s.homotopyIdHomologyProjectionInclusion).compRight f).hom := by
    funext i j
    exact (hTerm j).liftFromProjective_comp _ _
  rw [hfamilies]
  simpa only [Category.assoc, Category.id_comp] using
    (((s.homotopyIdHomologyProjectionInclusion).compRight f).eq_add_nullHomotopicMap).symm

end HomologicalComplex
