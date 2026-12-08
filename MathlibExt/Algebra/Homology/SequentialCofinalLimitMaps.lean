/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialCofinalReindexing
public import MathlibExt.Algebra.Homology.UnboundedRightDerivedComposition

/-!
# Limit restriction maps along a cofinal sequence

Let C be an abelian category with countable products, and let u : ℕ → ℕ
be monotone and cofinal. Initiality of the induced functor on ℕᵒᵖ gives
a natural isomorphism between the limits of an inverse system and its
restriction along u.

The restriction map followed by the n-th projection equals the u(n)-th
projection. Applying this construction degreewise gives a map between
the inverse limits of complexes of inverse systems, with degree q
component limit.pre on the degree q system.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.SequentialCofinalLimitMaps

universe uC vC

variable (u : SequentialCofinalIndex) {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasCountableProducts C]

local instance : HasLimitsOfShape ℕᵒᵖ C := AbelianCountable.hasSequentialLimits

abbrev restriction := SequentialCofinalReindexing.restriction u (C := C)
abbrev limC := lim (J := ℕᵒᵖ) (C := C)

/-- The natural limit isomorphism induced by the initial functor associated
with a monotone cofinal sequence. -/
def ordinaryIso : restriction u (C := C) ⋙ limC (C := C) ≅ limC (C := C) :=
  Functor.Initial.limIso u.functor

@[simp]
theorem ordinaryIso_inv_app (A : ℕᵒᵖ ⥤ C) :
    (ordinaryIso u).inv.app A = limit.pre A u.functor := rfl

@[reassoc]
theorem ordinary_projection (A : ℕᵒᵖ ⥤ C) (n : ℕ) :
    (ordinaryIso u).inv.app A ≫ limit.π (u.functor ⋙ A) (op n) =
      limit.π A (op (u.index n)) := by
  rw [ordinaryIso_inv_app, limit.pre_π]
  rfl

/-- The degreewise inverse-limit restriction map on a complex of inverse systems. -/
def strictMap (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :
    InverseSystemInjectiveModels.strict I ⟶ InverseSystemInjectiveModels.strict
      ((SequentialCofinalReindexing.complexes u).obj I) :=
  ((ordinaryIso u).inv.mapHomologicalComplex (ComplexShape.up ℤ)).app I ≫
    (UnboundedRightDerivedComposition.cochainComposition
      (restriction u (C := C)) (limC (C := C))).inv.app I

@[simp]
theorem strictMap_f (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) (q : ℤ) :
    (strictMap u I).f q = limit.pre (I.X q) u.functor := by
  change limit.pre (I.X q) u.functor ≫ 𝟙 _ = _
  exact Category.comp_id _

@[reassoc]
theorem strictMap_projection (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) (q : ℤ) (n : ℕ) :
    (strictMap u I).f q ≫ limit.π
        (((SequentialCofinalReindexing.complexes u).obj I).X q) (op n) =
      limit.π (I.X q) (op (u.index n)) := by
  rw [strictMap_f, limit.pre_π]
  rfl

end CochainComplex.SequentialCofinalLimitMaps
