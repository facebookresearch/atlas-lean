/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Homological.ContCohomology.ShortExact

/-!
# Additivity of maps on continuous cohomology

Mathlib's `ContinuousCohomology.map φ f n : Hⁿ(G, X) ⟶ Hⁿ(H, Y)` is the map on homology of the
cochain map `ContinuousCohomology.cochainsMap φ f`, which sends an invariant cochain `σ` to
`f ∘ σ ∘ φ`. That cochain map is additive in `f`, degree by degree on the standard resolutions, so
the homogeneous cochain functor `TopRep.homogeneousCochainsFunctor k G` is additive, and
`ContinuousCohomology.map φ` is additive in the morphism (`ContinuousCohomology.map_add`). In
particular the map induced by `m • f` is `m` times the map induced by `f`
(`ContinuousCohomology.map_nsmul`); with `φ` the identity and `f` the identity morphism, the map
on cohomology induced by multiplication by `m` is multiplication by `m`.
-/

@[expose] public section

universe u v

open CategoryTheory

namespace ContinuousCohomology

open TopRep

variable {k : Type u} {G H : Type v} [Ring k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {X : TopRep k G} {Y : TopRep k H}

-- The resolution maps are additive in the morphism.
private lemma resolutionMap_add' (φ : H →ₜ* G) (f g : res φ X ⟶ Y) :
    ∀ n, resolutionMap φ (f + g) n = resolutionMap φ f n + resolutionMap φ g n
  | 0 => rfl
  | n + 1 => TopRep.hom_ext (ContIntertwiningMap.ext (ContinuousLinearMap.ext fun F ↦
      ContinuousMap.ext fun x ↦ congr($(resolutionMap_add' φ f g n).hom (F (φ x)))))

-- The cochain maps are additive in the morphism.
private lemma cochainsMap_add' (φ : H →ₜ* G) (f g : res φ X ⟶ Y) :
    cochainsMap φ (f + g) = cochainsMap φ f + cochainsMap φ g := by
  ext i v
  exact Subtype.ext congr($(resolutionMap_add' φ f g (i + 1)).hom v.1)

-- The homogeneous cochain functor is additive.
instance : (homogeneousCochainsFunctor k G).Additive where
  map_add := cochainsMap_add' (.id G) _ _

-- The map on continuous cohomology induced by `φ` is additive in the morphism.
theorem map_add (φ : H →ₜ* G) (f g : res φ X ⟶ Y) (n : ℕ) :
    map φ (f + g) n = map φ f n + map φ g n :=
  (congrArg (HomologicalComplex.homologyMap · n) (cochainsMap_add' φ f g)).trans
    (HomologicalComplex.homologyMap_add _ _ n)

/-- Let `φ : H →ₜ* G` be a continuous homomorphism of topological groups, `X` a topological
representation of `G`, `Y` a topological representation of `H`, `f : res φ X ⟶ Y` a morphism of
topological representations of `H`, and `m` and `n` natural numbers. Then the map
`Hⁿ(G, X) ⟶ Hⁿ(H, Y)` on continuous cohomology induced by `m • f` is `m` times the map induced
by `f`. -/
theorem map_nsmul (φ : H →ₜ* G) (m : ℕ) (f : res φ X ⟶ Y) (n : ℕ) :
    map φ (m • f) n = m • map φ f n :=
  _root_.map_nsmul (AddMonoidHom.mk' (fun f ↦ map φ f n) fun f g ↦ map_add φ f g n) m f

end ContinuousCohomology
