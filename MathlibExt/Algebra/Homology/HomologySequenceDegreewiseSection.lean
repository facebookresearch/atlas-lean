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

public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Connecting maps from actual degreewise sections

The native connecting homomorphism can be computed using the given section
in its source degree and retraction in its target degree. The cycle lift is
constructed from the actual middle differential. Its boundary formula
follows from the native snake-lemma computation of the connecting map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type w} {c : ComplexShape I}
  (S : ShortComplex (HomologicalComplex C c)) (hS : S.ShortExact)
  (i j : I) (hij : c.Rel i j)
  (σi : (S.map (eval C c i)).Splitting)
  (σj : (S.map (eval C c j)).Splitting)

/-- The source cycle lifted through the actual degreewise section. -/
def sectionBoundaryLift : S.X₃.cycles i ⟶ S.X₂.X i :=
  S.X₃.iCycles i ≫ σi.s

/-- The actual middle differential followed by the target retraction. -/
def sectionBoundaryRepresentative : S.X₃.cycles i ⟶ S.X₁.X j :=
  (sectionBoundaryLift S i σi ≫ S.X₂.d i j) ≫ σj.r

theorem sectionBoundaryLift_g : sectionBoundaryLift S i σi ≫ S.g.f i = S.X₃.iCycles i := by
  rw [sectionBoundaryLift, Category.assoc, σi.s_g, Category.comp_id]

/-- The lifted cycle differential lies in the actual image of the first map. -/
theorem sectionBoundaryRepresentative_f :
    sectionBoundaryRepresentative S i j σi σj ≫ S.f.f j =
      sectionBoundaryLift S i σi ≫ S.X₂.d i j := by
  let x := sectionBoundaryLift S i σi ≫ S.X₂.d i j
  have hz : x ≫ S.g.f j = 0 := by
    change (sectionBoundaryLift S i σi ≫ S.X₂.d i j) ≫ S.g.f j = 0
    rw [Category.assoc, ← S.g.comm i j, ← Category.assoc,
      sectionBoundaryLift_g, S.X₃.iCycles_d]
  change (x ≫ σj.r) ≫ S.f.f j = x
  rw [Category.assoc, σj.r_f, comp_sub, Category.comp_id,
    ← Category.assoc, hz, zero_comp, sub_zero]

/-- The representative is an actual cycle in the target complex. -/
theorem sectionBoundaryRepresentative_isCycle :
    sectionBoundaryRepresentative S i j σi σj ≫ S.X₁.d j (c.next j) = 0 := by
  letI := hS.mono_f
  apply (cancel_mono (S.f.f (c.next j))).1
  rw [Category.assoc, ← S.f.comm j (c.next j), ← Category.assoc,
    sectionBoundaryRepresentative_f, Category.assoc, d_comp_d, comp_zero, zero_comp]

/-- The constructed lift into the actual target cycle object. -/
def sectionBoundaryCycleLift : S.X₃.cycles i ⟶ S.X₁.cycles j :=
  S.X₁.liftCycles (sectionBoundaryRepresentative S i j σi σj) (c.next j) rfl
    (sectionBoundaryRepresentative_isCycle S hS i j σi σj)

/-- The native connecting homomorphism is obtained from the actual
middle differential and degreewise section/retraction, with its native sign. -/
@[reassoc]
theorem homologyπ_δ_eq_sectionBoundaryCycleLift :
    S.X₃.homologyπ i ≫ hS.δ i j hij =
      sectionBoundaryCycleLift S hS i j σi σj ≫ S.X₁.homologyπ j := by
  have hlift : S.X₃.liftCycles (S.X₃.iCycles i) j (c.next_eq' hij)
      (S.X₃.iCycles_d i j) = 𝟙 (S.X₃.cycles i) := by
    apply (cancel_mono (S.X₃.iCycles i)).1
    rw [liftCycles_i, Category.id_comp]
  have hδ := hS.δ_eq i j hij (S.X₃.iCycles i) (S.X₃.iCycles_d i j)
    (sectionBoundaryLift S i σi) (sectionBoundaryLift_g S i σi)
    (sectionBoundaryRepresentative S i j σi σj)
    (sectionBoundaryRepresentative_f S i j σi σj) (c.next j) rfl
  simpa only [hlift, Category.id_comp, sectionBoundaryCycleLift] using hδ

/-- Projection along an actual complex map preserves the boundary cycle
formula. The original projection is retained in its native homology map. -/
@[reassoc]
theorem homologyπ_δ_comp_homologyMap_eq_sectionBoundaryCycleLift
    {T : HomologicalComplex C c} (π : S.X₁ ⟶ T) :
    S.X₃.homologyπ i ≫ hS.δ i j hij ≫ homologyMap π j =
      sectionBoundaryCycleLift S hS i j σi σj ≫ cyclesMap π j ≫ T.homologyπ j := by
  rw [← Category.assoc, homologyπ_δ_eq_sectionBoundaryCycleLift,
    Category.assoc, homologyπ_naturality]

end HomologicalComplex
