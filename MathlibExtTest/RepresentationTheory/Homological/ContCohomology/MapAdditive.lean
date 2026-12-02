/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RepresentationTheory.Homological.ContCohomology.MapAdditive

/-!
# Additivity of maps on continuous cohomology

The homogeneous cochain functor is additive, so `Functor.map_nsmul` applies to it; the map on
continuous cohomology is additive in the morphism; and the map induced by `m • 𝟙 X` along the
identity of `G` is `m • 𝟙`.
-/

namespace MathlibExtTest.MapAdditive

open CategoryTheory TopRep ContinuousCohomology

variable {k G H : Type} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

example : (homogeneousCochainsFunctor k G).Additive := inferInstance

-- The general `Functor.map_nsmul` applies to the homogeneous cochain functor.
example {X Y : TopRep k G} (m : ℕ) (f : X ⟶ Y) :
    cochainsMap (.id G) (m • f) = m • cochainsMap (.id G) f :=
  (homogeneousCochainsFunctor k G).map_nsmul

example {X : TopRep k G} {Y : TopRep k H} (φ : H →ₜ* G) (f g : res φ X ⟶ Y) (n : ℕ) :
    map φ (f + g) n = map φ f n + map φ g n :=
  ContinuousCohomology.map_add φ f g n

-- Multiplication by `m` on `X` induces multiplication by `m` on `Hⁿ(G, X)`.
example (X : TopRep k G) (m n : ℕ) :
    map (.id G) (m • 𝟙 X) n = m • 𝟙 (continuousCohomology n X) :=
  (ContinuousCohomology.map_nsmul (.id G) m (𝟙 X) n).trans (congrArg (m • ·) (map_id X n))

end MathlibExtTest.MapAdditive
