/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CochainComplex.NearCycleAdjacentQuotientReader
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimitEpiObstruction
meta import Lean.Elab.Tactic.Omega

/-!
# Compatible adjacent quotient readers and positive Roos lifting

The natural cokernel projection of the adjacent near-cycle map is epi. A lift
of a compatible quotient point retains every offset of the original homology
reader. Projectivity gives the converse exactly when the positive native Roos
obstruction of that point vanishes. The required countable products, exactness
and sequential limits are specified explicitly.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open CochainComplex.DecreasingDiagram

universe u v

namespace CochainComplex.DecreasingDiagram.AdjacentQuotient

variable {C : Type u} [Category.{v} C] [Abelian C]
    [HasCountableProducts C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasLimitsOfShape ℕᵒᵖ C] (F : ℤᵒᵖ ⥤ CochainComplex C ℤ) (p n : ℤ)

omit [HasCountableProducts C] [HasExactLimitsOfShape (Discrete ℕ) C] in
/-- An actual compatible lift retains every original quotient-homology reader component. -/
theorem reader_of_compatible_lift {P : C}
    (x : P ⟶ limit (cokernel (towerAdjacentMap F p n)))
    (y : P ⟶ limit (sequentialSuccessorTower (tower F p n)))
    (hy : y ≫ limMap (cokernel.π (towerAdjacentMap F p n)) = x) (r : ℕ) :
    y ≫ limit.π (sequentialSuccessorTower (tower F p n)) (op r) ≫
        AdjacentProjection.homologyProjection F p (r + 1) n (by omega) =
      x ≫ limit.π (cokernel (towerAdjacentMap F p n)) (op r) ≫
        (homologyReader F p n).app (op r) := by
  have h : y ≫ limit.π (sequentialSuccessorTower (tower F p n)) (op r) ≫
        (cokernel.π (towerAdjacentMap F p n)).app (op r) =
      x ≫ limit.π (cokernel (towerAdjacentMap F p n)) (op r) := by
    simpa only [Category.assoc, limMap_π] using
      congrArg (fun a => a ≫ limit.π (cokernel (towerAdjacentMap F p n)) (op r)) hy
  simpa only [Category.assoc, π_homologyReader_app] using
    congrArg (fun a => a ≫ (homologyReader F p n).app (op r)) h

/-- A projective compatible quotient point lifts exactly when its positive
obstruction is zero. Its original reader is retained at all depths by that lift. -/
theorem compatible_reader_lift_iff {P : C} [Projective P]
    (x : P ⟶ limit (cokernel (towerAdjacentMap F p n))) :
    (∃ y : P ⟶ limit (sequentialSuccessorTower (tower F p n)),
      y ≫ limMap (cokernel.π (towerAdjacentMap F p n)) = x ∧
      ∀ r : ℕ,
        y ≫ limit.π (sequentialSuccessorTower (tower F p n)) (op r) ≫
            AdjacentProjection.homologyProjection F p (r + 1) n (by omega) =
          x ≫ limit.π (cokernel (towerAdjacentMap F p n)) (op r) ≫
            (homologyReader F p n).app (op r)) ↔
      x ≫ sequentialEpiObstruction (cokernel.π (towerAdjacentMap F p n)) = 0 := by
  constructor
  · rintro ⟨y, hy, _⟩
    exact (sequentialEpi_limit_lift_iff (cokernel.π (towerAdjacentMap F p n)) x).1 ⟨y, hy⟩
  · intro hx
    obtain ⟨y, hy⟩ :=
      (sequentialEpi_limit_lift_iff (cokernel.π (towerAdjacentMap F p n)) x).2 hx
    exact ⟨y, hy, reader_of_compatible_lift F p n x y hy⟩

end CochainComplex.DecreasingDiagram.AdjacentQuotient
