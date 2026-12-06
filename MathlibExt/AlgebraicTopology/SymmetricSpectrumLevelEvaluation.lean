/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`TauCeti/AlgebraicTopology/Spectra/Colimits.lean` (TauCeti, commit
62bbc0596dc3539d488232e4e924a338548ea0a9):
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Tau Ceti contributors
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.SpectraSource.AlgebraicTopology.Spectra.Free
public import MathlibExt.CategoryTheory.Monoidal.Mod.ColimitsFree
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# Level evaluation of colimits of symmetric spectra

Symmetric spectra of pointed simplicial sets have all small colimits, and evaluation at each
level preserves them. The forgetful functor from sphere modules creates colimits. Under
`DayFunctor.equiv` these colimits are computed pointwise, and evaluation at
`FiniteBijection.mk k` preserves them. The comparison `PreservesCoproduct.iso` identifies the
level of a coproduct with the wedge of the levels. The theorem `Functor.map_isPushout`
identifies the evaluated square with a pushout, on all four original evaluated maps.

The free boundary endpoints are the objects `F_n(∂Δ[m]₊)` and `F_n(Δ[m]₊)` in free boundary
attachment diagrams. These are strict categorical colimits, not homotopy colimits. No
spectrum model structure is used here. The colimits have shape in universe `0`.

## References

* M. Hovey, B. Shipley and J. Smith, *Symmetric spectra*, J. Amer. Math. Soc. 13 (2000),
  Proposition 1.2.10 ([arXiv:math/9801077v2](https://arxiv.org/abs/math/9801077v2)).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.SpectraSource.SymmetricSpectrum

open _root_.CategoryTheory _root_.CategoryTheory.Limits MathlibExt.SpectraSource Simplicial

/-- Evaluation at each level preserves all small colimits of symmetric spectra. -/
instance evaluation_preservesColimits (k : ℕ) :
    PreservesColimitsOfSize.{0, 0} (SymmetricSpectrum.evaluation k) := by
  let _ := CategoryTheory.Mod.forgetCreatesColimits.{0} (C := SymmetricSequence.{0})
    SymmetricSequence.sphere
  exact inferInstanceAs (PreservesColimitsOfSize.{0, 0}
    (CategoryTheory.Mod.forget SymmetricSequence.sphere ⋙
      (_root_.CategoryTheory.MonoidalCategory.DayFunctor.equiv
        FiniteBijection PointedSSet.{0}).functor ⋙
      (_root_.CategoryTheory.evaluation FiniteBijection PointedSSet.{0}).obj
        (FiniteBijection.mk k)))

namespace LevelEvaluation

/-- Symmetric spectra have all small colimits. -/
instance symmetricSpectrum_hasColimitsOfSize : HasColimitsOfSize.{0, 0} SymmetricSpectrum :=
  CategoryTheory.Mod.hasColimits.{0} SymmetricSequence.sphere

abbrev boundarySource (n m : ℕ) : SymmetricSpectrum :=
  (PointedSSet.addBasepoint ⋙ SymmetricSpectrum.free n).obj
    ((SSet.boundary m : (Δ[m] : SSet.{0}).Subcomplex) : SSet.{0})

abbrev boundaryTarget (n m : ℕ) : SymmetricSpectrum :=
  (PointedSSet.addBasepoint ⋙ SymmetricSpectrum.free n).obj (Δ[m] : SSet.{0})

theorem levelEvaluation_preservesColimits (k : ℕ) :
    PreservesColimitsOfSize.{0, 0} (SymmetricSpectrum.evaluation k) :=
  evaluation_preservesColimits k

def levelCofan_isColimit {ι : Type} (F : ι → SymmetricSpectrum) (k : ℕ) :
    IsColimit ((SymmetricSpectrum.evaluation k).mapCocone (Cofan.mk (∐ F) (Sigma.ι F))) :=
  isColimitOfPreserves (SymmetricSpectrum.evaluation k) (coproductIsCoproduct F)

theorem level_isPushout {A B C D : SymmetricSpectrum} {f : A ⟶ B} {g : A ⟶ C} {inl : B ⟶ D}
    {inr : C ⟶ D} (h : IsPushout f g inl inr) (k : ℕ) :
    IsPushout ((SymmetricSpectrum.evaluation k).map f) ((SymmetricSpectrum.evaluation k).map g)
      ((SymmetricSpectrum.evaluation k).map inl) ((SymmetricSpectrum.evaluation k).map inr) :=
  (SymmetricSpectrum.evaluation k).map_isPushout h

end LevelEvaluation

end MathlibExt.SpectraSource.SymmetricSpectrum
