/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Sites.Canonical

@[expose] public section

universe u

namespace WantedExt.AlgebraicGeometry.EtaleSubcanonical

open CategoryTheory _root_.AlgebraicGeometry

/-- The big étale topology on schemes and the small étale topology of every scheme `X`
are subcanonical. For every scheme `T` over `X`, the presheaf `U ↦ Hom_X(U, T)` on
`X.Etale` is a sheaf, without requiring `T` to be étale over `X`. For every scheme `T`,
the presheaf `U ↦ Hom(U, T)` on the same small site is also a sheaf.

Sources: The Stacks Project, Lemma 35.13.7 (Tag 023Q), Lemma 59.15.8 (Tag 03O3),
and Section 34.4 (Tag 0214), at commit `a04446e57ec1fbc252a871afcec7752fb2807b14`.
https://stacks.math.columbia.edu/tag/023Q
https://stacks.math.columbia.edu/tag/03O3
https://stacks.math.columbia.edu/tag/0214 -/
public theorem_wanted etaleSubcanonical (X : Scheme.{u}) :
    GrothendieckTopology.Subcanonical Scheme.etaleTopology.{u} ∧
    (Scheme.smallEtaleTopology X).Subcanonical ∧
    (∀ T : Over X, Presieve.IsSheaf (Scheme.smallEtaleTopology X)
      ((Scheme.Etale.forget X).op ⋙ yoneda.obj T)) ∧
    (∀ T : Scheme.{u}, Presieve.IsSheaf (Scheme.smallEtaleTopology X)
      ((Scheme.Etale.forget X ⋙ Over.forget X).op ⋙ yoneda.obj T))

end WantedExt.AlgebraicGeometry.EtaleSubcanonical
