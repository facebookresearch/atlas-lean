/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.Homological.ContCohomology.DiscreteGroupComparison
public import MathlibExt.RepresentationTheory.Homological.ContCohomology.LongExactSequence
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
public import Mathlib.Topology.AlexandrovDiscrete
import all MathlibExt.RepresentationTheory.Homological.ContCohomology.DiscreteGroupCochains
import all MathlibExt.RepresentationTheory.Homological.ContCohomology.DiscreteGroupComparison

/-!
# The connecting map of continuous cohomology of a discrete group

Let `G` be a group with the discrete topology and `0 → X₁ → X₂ → X₃ → 0` a short complex of
topological representations of `G` satisfying `TopRep.ContShortExact`. Under the isomorphisms
`ContinuousCohomology.discreteIso` of continuous cohomology with group cohomology, the connecting
map `ContinuousCohomology.δ` of continuous cohomology is the connecting map `groupCohomology.δ` of
the underlying short exact sequence of representations.

* `TopRep.toRepFunctor k G`: the functor `TopRep k G ⥤ Rep k G` forgetting the topologies.
* `TopRep.ContShortExact.shortExact_map_toRepFunctor`: the underlying short complex of
  representations is short exact.
* `ContinuousCohomology.δ_comp_discreteIso_hom`: `δ` commutes with `discreteIso`.
-/

@[expose] public section

open CategoryTheory

namespace TopRep

universe w u v

variable (k : Type u) (G : Type v) [Ring k] [TopologicalSpace k] [Monoid G]

/-- The functor from topological representations of `G` over `k` to `k`-linear representations of
`G`, forgetting the topologies: it sends `X` to `X.toRep`, and a continuous intertwining map to
the underlying intertwining map. -/
noncomputable def toRepFunctor : TopRep.{w, u, v} k G ⥤ Rep.{w, u, v} k G where
  obj X := X.toRep
  map f := Rep.ofHom f.hom.toIntertwiningMap
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (toRepFunctor k G).Additive where
  map_add := rfl

end TopRep

end

public section

open CategoryTheory

namespace TopRep.ContShortExact

universe w u v

variable {k : Type u} {G : Type v} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]

/-- Let `0 → X₁ → X₂ → X₃ → 0` be a short complex of topological representations satisfying
`TopRep.ContShortExact`. Then the underlying short complex of `k`-linear representations is short
exact. -/
theorem shortExact_map_toRepFunctor {S : ShortComplex (TopRep.{w, u, v} k G)}
    (hS : ContShortExact S) : (S.map (toRepFunctor k G)).ShortExact where
  exact := (ShortComplex.exact_map_iff_of_faithful _ (forget₂ (Rep k G) (ModuleCat k))).1
    ((ShortComplex.moduleCat_exact_iff _).2 fun x hx => hS.exact x hx)
  mono_f := (Rep.mono_iff_injective _).2 hS.isEmbedding_f.injective
  epi_g := by
    rw [Rep.epi_iff_surjective]
    obtain ⟨s, hs⟩ := hS.exists_section
    exact fun z => ⟨s z, hs z⟩

end TopRep.ContShortExact

namespace TopRep

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

-- Evaluation at tuples commutes with the resolution maps: `(f ∘ c) (t) = f (c (t))`.
private theorem evalAt_resolutionMap {X Y : TopRep.{u, u, u} k G} (f : X ⟶ Y) :
    ∀ (m : ℕ) (c : resolutionX X m) (t : Fin m → G),
      evalAt Y m ((ContinuousCohomology.resolutionMap (.id G) f m).hom c) t =
        f.hom (evalAt X m c t)
  | 0, _, _ => rfl
  | m + 1, c, t => by
      change evalAt Y m ((ContinuousCohomology.resolutionMap (.id G) f m).hom (c (t 0)))
        (Fin.tail t) = _
      rw [evalAt_resolutionMap]
      rfl

variable [DiscreteTopology G]

-- The cochain isomorphism is natural in the representation.
private theorem homogeneousCochainsIso_hom_naturality {X Y : TopRep.{u, u, u} k G} (f : X ⟶ Y) :
    (ContinuousCohomology.cochainsModuleCatFunctor k G).map f ≫ (homogeneousCochainsIso Y).hom =
      (homogeneousCochainsIso X).hom ≫
        (groupCohomology.cochainsFunctor k G).map ((toRepFunctor k G).map f) := by
  ext n c g
  exact evalAt_resolutionMap f (n + 1) c.1 (Fin.partialProd g)

-- The isomorphism between the forgotten continuous cochains of a short complex of topological
-- representations and the inhomogeneous cochains of the underlying short complex of
-- representations.
private noncomputable def cochainsShortComplexIso (S : ShortComplex (TopRep.{u, u, u} k G)) :
    S.map (ContinuousCohomology.cochainsModuleCatFunctor k G) ≅
      (S.map (toRepFunctor k G)).map (groupCohomology.cochainsFunctor k G) :=
  ShortComplex.isoMk (homogeneousCochainsIso S.X₁) (homogeneousCochainsIso S.X₂)
    (homogeneousCochainsIso S.X₃) (homogeneousCochainsIso_hom_naturality S.f).symm
    (homogeneousCochainsIso_hom_naturality S.g).symm

end TopRep

namespace ContinuousCohomology

open TopRep

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [DiscreteTopology G] [IsTopologicalGroup G]

-- A rearrangement of composites in a category.
private theorem comp_aux {C : Type*} [Category C] {A B D D' E F : C} (x : A ⟶ B) (d : B ⟶ D)
    (e : D' ≅ D) (t₁ : D ⟶ E) (t₃ : B ⟶ F) (d' : F ⟶ E) (h : d ≫ t₁ = t₃ ≫ d') :
    (x ≫ d ≫ e.inv) ≫ e.hom ≫ t₁ = (x ≫ t₃) ≫ d' := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc, h]

/-- **The connecting map of continuous cohomology of a discrete group is that of group
cohomology.** Let `G` be a group with the discrete topology and `0 → X₁ → X₂ → X₃ → 0` a short
complex of topological representations of `G` over a commutative ring `k` with a topology,
satisfying `TopRep.ContShortExact`. Then under the isomorphisms `discreteIso` of continuous
cohomology with group cohomology, the connecting map `δ : Hⁱ_cts(G, X₃) → Hʲ_cts(G, X₁)`,
`j = i + 1`, is the connecting map `groupCohomology.δ` of the underlying short exact sequence of
representations (`TopRep.ContShortExact.shortExact_map_toRepFunctor`). The local compactness of
`G` that `δ` asks for holds for every discrete group, by Mathlib's instance
`AlexandrovDiscrete.toLocallyCompactSpace`. -/
theorem δ_comp_discreteIso_hom {S : ShortComplex (TopRep.{u, u, u} k G)} (hS : ContShortExact S)
    (i j : ℕ) (hij : i + 1 = j) :
    δ hS i j hij ≫ (discreteIso S.X₁ j).hom =
      (discreteIso S.X₃ i).hom ≫ groupCohomology.δ hS.shortExact_map_toRepFunctor i j hij := by
  have h := HomologicalComplex.HomologySequence.δ_naturality (cochainsShortComplexIso S).hom
    (map_cochainsModuleCatFunctor_shortExact hS)
    (groupCohomology.map_cochainsFunctor_shortExact hS.shortExact_map_toRepFunctor) i j hij
  have e₁ : (discreteIso S.X₁ j).hom = (toModuleCatHomologyIso S.X₁ j).hom ≫
      HomologicalComplex.homologyMap (cochainsShortComplexIso S).hom.τ₁ j := rfl
  have e₃ : (discreteIso S.X₃ i).hom = (toModuleCatHomologyIso S.X₃ i).hom ≫
      HomologicalComplex.homologyMap (cochainsShortComplexIso S).hom.τ₃ i := rfl
  rw [e₁, e₃, δ]
  exact comp_aux _ _ _ _ _ _ h

end ContinuousCohomology

end
