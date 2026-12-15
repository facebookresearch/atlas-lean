/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.FirstQuadrantTotalCompatibility
public import MathlibExt.Algebra.Homology.BoundedBelowRestrictionQuasiIso

/-!
# Quasi-isomorphisms on the original bounded integer total

The original nonnegative column maps give a first-quadrant total
quasi-isomorphism. The earned translated-total comparison commutes
with the actual original total map. Original termwise support then
allows native bounded-below restriction to reflect the result back
to the original integer total. No total-model Iso is supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
    [(ComplexShape.down ℤ).TensorSigns]
    {M N : HomologicalComplex₂ C (.down ℤ) (.down ℤ)}
    [M.HasTotal (.down ℤ)] [N.HasTotal (.down ℤ)]

/-- Actual column quasi-isomorphisms and original support earn the original total result. -/
theorem quasiIso_totalMap_of_boundedBelow_columns (f : M ⟶ N) (a : ℤ)
    (hlowM : ∀ p q : ℤ, p < a → IsZero ((M.X p).X q))
    (hnegM : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))
    (hlowN : ∀ p q : ℤ, p < a → IsZero ((N.X p).X q))
    (hnegN : ∀ p q : ℤ, q < 0 → IsZero ((N.X p).X q))
    (hf : ∀ p : ℤ, a ≤ p → QuasiIso
      (restrictionMap (f.f p) ComplexShape.embeddingUpNat.op)) :
    QuasiIso (HomologicalComplex₂.total.map f (.down ℤ)) := by
  let r := restrictionMap (HomologicalComplex₂.total.map f (.down ℤ))
    (ComplexShape.embeddingUpIntGE a).op
  let g := HomologicalComplex₂.total.map
    ((firstQuadrantRestrictionFunctor (C := C) a).map f) (.down ℕ)
  letI : QuasiIso g :=
    quasiIso_totalMap_of_objwise_firstQuadrant
      ((firstQuadrantRestrictionFunctor (C := C) a).map f)
      (fun i => hf (a + (i : ℤ)) (by omega))
  letI : QuasiIso ((firstQuadrantTotalIso M a hlowM hnegM).hom ≫ r) := by
    rw [← firstQuadrantTotalIso_naturality a f hlowM hnegM hlowN hnegN]
    infer_instance
  have hr : QuasiIso r :=
    quasiIso_of_comp_left (firstQuadrantTotalIso M a hlowM hnegM).hom r
  exact quasiIso_of_boundedBelow_restriction (HomologicalComplex₂.total.map f (.down ℤ)) a
    (isZero_total_X_of_horizontal_bound M a hlowM hnegM)
    (isZero_total_X_of_horizontal_bound N a hlowN hnegN) hr

end HomologicalComplex₂
