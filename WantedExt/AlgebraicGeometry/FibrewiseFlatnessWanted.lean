/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Noetherian
public import MathlibExt.RingTheory.LocalRing.FlatTower

/-!
# Fibrewise criterion of flatness over a locally Noetherian base
-/

@[expose] public section

namespace WantedExt.AlgebraicGeometry.FibrewiseFlatnessWanted

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry

universe u

/-- **Fibrewise criterion of flatness over a locally Noetherian base.** Let `X` and `Y` be
schemes locally of finite type over a locally Noetherian scheme `S`, and let `f : X ⟶ Y` be an
`S`-morphism. If `X` is flat over `S`, then `f` is flat if and only if its induced morphism
`pX.fiber s ⟶ pY.fiber s` is flat for every point `s : S`.

Source: the Stacks project, version of 14 July 2026, More on Morphisms, Lemma 37.16.3
(Tag 039D, https://stacks.math.columbia.edu/tag/039D) and Theorem 37.16.1 (Tag 039B);
Morphisms, Lemma 29.26.8 (Tag 01U9); Algebra, Lemma 10.99.15 (Tag 00MP). -/
theorem_wanted flat_iff_flat_fibers (S X Y : Scheme.{u}) (pX : X ⟶ S) (pY : Y ⟶ S)
    [hS : IsLocallyNoetherian S] [hX : LocallyOfFiniteType pX] [hY : LocallyOfFiniteType pY]
    [hflat : Flat pX] (f : X ⟶ Y) (hf : f ≫ pY = pX) :
    Flat f ↔ ∀ s : S,
      Flat (pullback.map pX (S.fromSpecResidueField s) pY (S.fromSpecResidueField s)
        f (𝟙 _) (𝟙 S) (by simpa using hf.symm) (by simp) : pX.fiber s ⟶ pY.fiber s)

end WantedExt.AlgebraicGeometry.FibrewiseFlatnessWanted
