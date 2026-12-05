/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Homological.ContCohomology.CoindTopology
public import Mathlib.Algebra.Category.ModuleCat.Topology.Homology
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Short exact sequences of continuous cochains

A short exact sequence `0 → X₁ → X₂ → X₃ → 0` of topological representations of a topological
group `G` need not give a short exact sequence of continuous cochains: a continuous cochain with
values in `X₃` may have no continuous lift to `X₂`, and the preimage in `X₁` of a cochain with
values in the image of `X₁` may fail to be continuous. `TopRep.ContShortExact S` asks for what the
lifting needs: the first map is a topological embedding, the sequence is exact in the middle, the
second map has a continuous (not necessarily additive) section `s`, and `G` acts jointly
continuously on `X₂`. For locally compact `G`, invariant cochains then lift. In degree `n`,
write `Y₂` and `Y₃` for the `n`-th terms of the resolutions of `X₂` and `X₃`
(`TopRep.resolutionX`); an invariant cochain with values in `X₃` is an invariant element `F₃`
of `C(G, Y₃)`, so `F₃` is `x ↦ x • F₃ 1`.
With `s'` the continuous section of `Y₂ → Y₃` induced by `s`
(`ContinuousCohomology.exists_section_resolutionMap`), `x ↦ x • s' (F₃ 1)` is an invariant lift
of `F₃`, continuous because `G` acts jointly continuously on `Y₂` when `G` is locally compact
(`TopRep.continuous_resolutionX_smul`). So, with `G` locally compact, the forgotten cochain
complexes, in `ModuleCat k`, form a short exact sequence
(`ContinuousCohomology.map_cochainsModuleCatFunctor_shortExact`); `TopModuleCat k` need not be
abelian (it is not, for instance, when `k` is a nontrivial ring with the discrete topology). All
four conditions hold for discrete modules with a jointly continuous (smooth) action.
-/

@[expose] public section

universe u v

open CategoryTheory ContRepresentation Topology

variable {k : Type u} {G : Type v} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

namespace TopRep

-- A short complex of topological representations whose continuous cochains, for locally compact
-- `G`, form a short exact sequence in every degree
-- (`ContinuousCohomology.map_cochainsModuleCatFunctor_shortExact`): the first map is an
-- embedding, the complex is exact in the middle, the second map has a continuous, not
-- necessarily additive, section, and the action on the middle term is jointly continuous.
structure ContShortExact (S : ShortComplex (TopRep k G)) : Prop where
  isEmbedding_f : IsEmbedding S.f
  exact : ∀ y, S.g y = 0 → y ∈ Set.range S.f
  exists_section : ∃ s : C(S.X₃, S.X₂), ∀ z, S.g (s z) = z
  continuous_smul : Continuous fun p : G × S.X₂ ↦ S.X₂.ρ p.1 p.2

variable (k G) in
-- The homogeneous cochain complex, as a functor.
@[simps]
def homogeneousCochainsFunctor : TopRep k G ⥤ CochainComplex (TopModuleCat k) ℕ where
  obj X := homogeneousCochains X
  map f := ContinuousCohomology.cochainsMap (.id G) f
  map_id X := ContinuousCohomology.cochainsMap_id X
  map_comp f g := ContinuousCohomology.cochainsMap_comp (.id G) (.id G) f g

-- The resolution maps of the zero morphism vanish.
private lemma resolutionMap_zero' {X Y : TopRep k G} :
    ∀ n, ContinuousCohomology.resolutionMap (.id G) (0 : X ⟶ Y) n = 0
  | 0 => rfl
  | n + 1 => TopRep.hom_ext (ContIntertwiningMap.ext (ContinuousLinearMap.ext fun F ↦
      ContinuousMap.ext fun x ↦ congr($(resolutionMap_zero' n).hom (F x))))

-- The homogeneous cochain functor preserves zero morphisms.
instance : (homogeneousCochainsFunctor k G).PreservesZeroMorphisms where
  map_zero X Y := by
    ext i v
    exact Subtype.ext congr($(resolutionMap_zero' (X := X) (Y := Y) (i + 1)).hom v.1)

end TopRep

namespace ContinuousCohomology

open TopRep

variable (k G) in
-- The homogeneous cochain complex followed by the forgetful functor to `ModuleCat k`.
abbrev cochainsModuleCatFunctor : TopRep k G ⥤ CochainComplex (ModuleCat k) ℕ :=
  homogeneousCochainsFunctor k G ⋙ (forget₂ (TopModuleCat k) (ModuleCat k)).mapHomologicalComplex _

-- An invariant element of `C(G, Y)` is determined by its value at `1`.
private lemma coind₁_invariant_apply {Y : TopRep k G} (F : C(G, Y)) (hF : F ∈ Y.ρ.coind₁.invariants)
    (x : G) : F x = Y.ρ x (F 1) := by
  have := DFunLike.congr_fun (hF x) x
  simpa using this.symm

/-- Let `0 → X₁ → X₂ → X₃ → 0` be a short complex of topological representations of a locally
compact group `G` such that `X₁ → X₂` is a topological embedding, the complex is exact at `X₂`,
`X₂ → X₃` has a continuous (not necessarily additive) section, and `G` acts jointly continuously
on `X₂` (`TopRep.ContShortExact`). Then the complexes of homogeneous continuous cochains, as
complexes of `k`-modules, form a short exact sequence. -/
theorem map_cochainsModuleCatFunctor_shortExact [LocallyCompactSpace G]
    {S : ShortComplex (TopRep k G)} (hS : ContShortExact S) :
    (S.map (cochainsModuleCatFunctor k G)).ShortExact := by
  have hfg : ∀ y, S.g y = 0 ↔ y ∈ Set.range S.f := fun y ↦
    ⟨hS.exact y, by rintro ⟨x, rfl⟩; exact congr($(S.zero).hom x)⟩
  obtain ⟨s, hs⟩ := hS.exists_section
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  refine
    { exact := ?_
      mono_f := ?_
      epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff]
    intro v hv
    obtain ⟨a, ha⟩ := (resolutionMap_eq_zero_iff S.f S.g hS.isEmbedding_f hfg (n + 1) v.1).1
      (congr($(hv).1))
    refine ⟨⟨a, fun g ↦ (isEmbedding_resolutionMap S.f hS.isEmbedding_f (n + 1)).injective ?_⟩,
      Subtype.ext ha⟩
    exact ((resolutionMap (.id G) S.f (n + 1)).hom.isIntertwining g a).trans
      ((congrArg _ ha).trans ((v.2 g).trans ha.symm))
  · rw [ModuleCat.mono_iff_injective]
    intro v w hvw
    exact Subtype.ext ((isEmbedding_resolutionMap S.f hS.isEmbedding_f (n + 1)).injective
      congr($(hvw).1))
  · rw [ModuleCat.epi_iff_surjective]
    intro v
    obtain ⟨s', hs'⟩ := exists_section_resolutionMap S.g s hs n
    let w := s' (v.1 1)
    let F : C(G, resolutionX S.X₂ n) :=
      ⟨fun x ↦ (resolutionX S.X₂ n).ρ x w,
        (continuous_resolutionX_smul hS.continuous_smul n).comp
          (continuous_id.prodMk continuous_const)⟩
    refine ⟨⟨F, fun g ↦ ContinuousMap.ext fun x ↦ ?_⟩, Subtype.ext (ContinuousMap.ext fun x ↦ ?_)⟩
    · change (resolutionX S.X₂ n).ρ g ((resolutionX S.X₂ n).ρ (g⁻¹ * x) w) =
        (resolutionX S.X₂ n).ρ x w
      rw [ContRepresentation.apply_apply, mul_inv_cancel_left]
    · exact ((resolutionMap (.id G) S.g n).hom.isIntertwining x w).trans
        ((congrArg _ (hs' _)).trans (coind₁_invariant_apply v.1 v.2 x).symm)

end ContinuousCohomology
