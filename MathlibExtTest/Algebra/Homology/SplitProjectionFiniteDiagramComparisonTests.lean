/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SplitProjection.FiniteComparison
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Two-point coefficient diagrams of an arbitrary-abelian split projection

The actual constant-diagram functor on two discrete points transports the existing
split-projection grid. Native pointwise limits and colimits supply its preservation
instances. The finite-column criterion therefore applies to the actual mapped
bicomplex, and the original second-summand class remains nonzero in the diagram.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂
open HomologicalComplex₂.SplitProjection

universe u v

namespace MathlibExtTest.SplitProjectionFiniteDiagramComparison

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The actual coefficient functor forms a constant diagram on two discrete points. -/
private abbrev diagonal : C ⥤ Discrete (Fin 2) ⥤ C := Functor.const (Discrete (Fin 2))

/-- The concrete constant-diagram coefficient functor preserves addition pointwise. -/
private instance diagonal_additive : (diagonal (C := C)).Additive where
  map_add := by
    intro X Y f g
    apply NatTrans.ext
    funext j
    rfl

example (A B : C) (g : B ≅ B) (N : ℕ) :
    QuasiIso ((mapBicomplex diagonal (grid A B)).partialTotalHom
      ((mapBicomplexFunctor diagonal).map (gridMap (0 : A ⟶ A) g.hom)) N) :=
  quasiIso_mappedGridPartialTotalMap diagonal (0 : A ⟶ A) g.hom N

example (A B : C) (p : ℕ) :
    (((grid A B).partialTotalStepShortComplex p).map
      (diagonal.mapHomologicalComplex (ComplexShape.down ℕ))).ShortExact :=
  mapPartialTotalStepShortExact diagonal (grid A B) p

example (A B : C) (hB : ¬ IsZero B) : diagonal.map (columnZeroClass A B) ≠ 0 := by
  intro h
  have hz := congrArg (fun f : diagonal.obj B ⟶
      diagonal.obj ((column A B).homology 0) ↦ f.app (Discrete.mk (0 : Fin 2))) h
  change columnZeroClass A B = 0 at hz
  exact columnZeroClass_ne_zero A B hB hz

end MathlibExtTest.SplitProjectionFiniteDiagramComparison
