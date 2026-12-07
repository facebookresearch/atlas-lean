/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.CategoryTheory.FintypeCat
public import MathlibExt.AlgebraicGeometry.EtaleFibreFrobenius
public import MathlibExt.AlgebraicGeometry.FiniteEtaleGroupSepClosed

set_option autoImplicit false

@[expose] public section

namespace WantedExt.AlgebraicGeometry.FiniteEtaleSepClosedWanted

open CategoryTheory _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open MathlibExt.AlgebraicGeometry.EtaleFibreFrobenius

universe u

/-- Over a separably closed field `k`, the functor of `k`-points is an equivalence from finite
étale schemes over `Spec k` to finite sets, including the empty set. Its inclusion into `Type`
is naturally isomorphic to `fibreFunctor` at the identity of `Spec k`, whose objects are
`{s : Spec k ⟶ Y.left // s ≫ Y.hom = 𝟙 (Spec k)}` and whose morphisms act by postcomposition.

The constant-scheme classification `finiteEtaleIsoConstant` and the identification of its
points `pointsEquivOfIsoConstant` explain this equivalence.

Sources: Stacks Project, Example 58.5.1 (Tag 0BN8),
https://stacks.math.columbia.edu/tag/0BN8, and Lemma 29.37.7 (Tag 02GL),
https://stacks.math.columbia.edu/tag/02GL. -/
theorem_wanted finiteEtalePointsEquivalence (k : Type u) [Field k] [IsSepClosed k] :
    ∃ F : FiniteEtaleOver (Spec (.of k)) ⥤ FintypeCat.{u},
      F.IsEquivalence ∧
        Nonempty (F ⋙ FintypeCat.incl ≅ fibreFunctor (𝟙 (Spec (.of k))))

end WantedExt.AlgebraicGeometry.FiniteEtaleSepClosedWanted
