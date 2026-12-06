/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.MixedHomSnakeNaturality

/-!
# The precise initial mixed-quotient obstruction

For a projective source, the native snake sequence identifies the kernel
of the first mixed quotient map with the image of its normalized boundary.
Thus the first quotient map is monic exactly when that actual boundary is
zero. The zero boundary is a criterion proved equivalent to monicity, not
an input used to assert unconditional quotient exactness.

Place: CategoryTheory/homological-algebra/resolutions-and-derived-functors |
  Ext groups in abelian categories
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian

universe uC vC uD vD eC eD

namespace CategoryTheory.Abelian.Ext.FunctorImageCokernel

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{eC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{eD} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {S : ShortComplex C} (hS : S.ShortExact) (X : C) [Projective X] (α : F ⟶ G)

/-- The canonical obstruction complex entering the first mixed quotient term. -/
def mixedInitialObstructionComplex : ShortComplex AddCommGrpCat.{max eC eD} :=
  ShortComplex.mk (mixedHomSnakeBoundary hS X α)
    (AddCommGrpCat.uliftFunctor.map (covariantMixedMiddle α X S 0).f) (by
      rw [mixedHomSnakeBoundary, Category.assoc,
        (mixedHomSnakeQuotientIso hS X α).hom.comm₁₂, ← Category.assoc,
        (mixedHomSnake hS X α).δ_L₃_f, CategoryTheory.Limits.zero_comp])

/-- Native snake exactness identifies the actual boundary image with the first quotient kernel. -/
theorem mixedInitialObstructionComplex_exact : (mixedInitialObstructionComplex hS X α).Exact := by
  let e : (mixedHomSnake hS X α).L₂' ≅ mixedInitialObstructionComplex hS X α :=
    ShortComplex.isoMk (Iso.refl _) (mixedHomSnakeFirstQuotientIso hS X α)
      (mixedHomSnakeMiddleQuotientIso hS X α) (by rfl)
      (mixedHomSnakeQuotientIso hS X α).hom.comm₁₂
  exact ShortComplex.exact_of_iso e (mixedHomSnake hS X α).L₂'_exact

/-- The first physical mixed quotient map is monic exactly when the earned normalized snake boundary vanishes. -/
theorem covariantMixedMiddle_first_mono_iff :
    Mono (covariantMixedMiddle α X S 0).f ↔ mixedHomSnakeBoundary hS X α = 0 := by
  constructor
  · intro h
    haveI := h
    haveI : Mono (AddCommGrpCat.uliftFunctor.map (covariantMixedMiddle α X S 0).f) :=
      inferInstance
    apply (cancel_mono (AddCommGrpCat.uliftFunctor.map (covariantMixedMiddle α X S 0).f)).1
    rw [(mixedInitialObstructionComplex hS X α).zero, CategoryTheory.Limits.zero_comp]
  · intro h
    have hm := ((mixedInitialObstructionComplex hS X α).exact_iff_mono h).1
      (mixedInitialObstructionComplex_exact hS X α)
    have hinj := (AddCommGrpCat.mono_iff_injective _).mp hm
    apply (AddCommGrpCat.mono_iff_injective _).mpr
    intro a b hab
    exact congrArg ULift.down (hinj (congrArg ULift.up hab))

end CategoryTheory.Abelian.Ext.FunctorImageCokernel
