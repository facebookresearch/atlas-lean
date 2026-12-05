/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.SpectraSource.AlgebraicTopology.Spectra.Free
public import MathlibExt.CategoryTheory.Monoidal.Mod.ColimitsFree
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# Level evaluation of colimits of symmetric spectra

The carrier `SymmetricSpectrum = Mod SymmetricSequence.sphere` has colimits through the module
colimit provider `CategoryTheory.Mod.hasColimits` (`symmetricSpectrum_hasColimitsOfSize`).
Evaluation at level `k` preserves them (`levelEvaluation_preservesColimits`). The proof goes
through the module forgetful functor, which creates colimits (`Mod.forgetCreatesColimits`), then
the tautological equivalence
`DayFunctor.equiv`, then evaluation of functors at `FiniteBijection.mk k`. Consequently:

* the literal coproduct cofan `Cofan.mk (∐ F) (Sigma.ι F)` of any family of symmetric spectra is
  carried to a colimit cocone at every level, the level wedge (`levelCofan_isColimit`);
* every pushout square is carried to a pushout square at every level, with both legs
  (`level_isPushout`).

The sources and targets `F_n(∂Δ[m]₊)` and `F_n(Δ[m]₊)` of the free boundary generators are recorded
as `boundarySource` and `boundaryTarget`. This file uses only the free spectra and the module
colimit provider. No model structure is asserted.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.SpectraSource.SymmetricSpectrum.LevelEvaluation

open _root_.CategoryTheory _root_.CategoryTheory.Limits MathlibExt.SpectraSource Simplicial

/-- Colimits of symmetric spectra from the module colimit provider. -/
theorem symmetricSpectrum_hasColimitsOfSize : HasColimitsOfSize.{0, 0} SymmetricSpectrum :=
  CategoryTheory.Mod.hasColimits.{0} SymmetricSequence.sphere

attribute [local instance] symmetricSpectrum_hasColimitsOfSize

/-- The source `F_n(∂Δ[m]₊)` of a free boundary generator. -/
abbrev boundarySource (n m : ℕ) : SymmetricSpectrum :=
  (PointedSSet.addBasepoint ⋙ SymmetricSpectrum.free n).obj
    ((SSet.boundary m : (Δ[m] : SSet.{0}).Subcomplex) : SSet.{0})

/-- The target `F_n(Δ[m]₊)` of a free boundary generator. -/
abbrev boundaryTarget (n m : ℕ) : SymmetricSpectrum :=
  (PointedSSet.addBasepoint ⋙ SymmetricSpectrum.free n).obj (Δ[m] : SSet.{0})

/-- Level evaluation preserves colimits, through the module creation chain. -/
theorem levelEvaluation_preservesColimits (k : ℕ) :
    PreservesColimitsOfSize.{0, 0} (SymmetricSpectrum.evaluation k) := by
  let _ := CategoryTheory.Mod.forgetCreatesColimits.{0} (C := SymmetricSequence.{0})
    SymmetricSequence.sphere
  exact inferInstanceAs (PreservesColimitsOfSize.{0, 0}
    (CategoryTheory.Mod.forget SymmetricSequence.sphere ⋙
      (_root_.CategoryTheory.MonoidalCategory.DayFunctor.equiv
        FiniteBijection PointedSSet.{0}).functor ⋙
      (_root_.CategoryTheory.evaluation FiniteBijection PointedSSet.{0}).obj
        (FiniteBijection.mk k)))

attribute [local instance] levelEvaluation_preservesColimits

/-- **Level wedge.** Evaluation at level `k` carries the literal coproduct cofan of a family of
symmetric spectra to a colimit cocone of pointed simplicial sets. -/
def levelCofan_isColimit {ι : Type} (F : ι → SymmetricSpectrum) (k : ℕ) :
    IsColimit ((SymmetricSpectrum.evaluation k).mapCocone (Cofan.mk (∐ F) (Sigma.ι F))) :=
  isColimitOfPreserves _ (coproductIsCoproduct F)

/-- Level evaluation carries any pushout square of symmetric spectra to a pushout square. -/
theorem level_isPushout {A B C D : SymmetricSpectrum} {f : A ⟶ B} {g : A ⟶ C} {inl : B ⟶ D}
    {inr : C ⟶ D} (h : IsPushout f g inl inr) (k : ℕ) :
    IsPushout ((SymmetricSpectrum.evaluation k).map f) ((SymmetricSpectrum.evaluation k).map g)
      ((SymmetricSpectrum.evaluation k).map inl) ((SymmetricSpectrum.evaluation k).map inr) :=
  h.map _

end MathlibExt.SpectraSource.SymmetricSpectrum.LevelEvaluation
