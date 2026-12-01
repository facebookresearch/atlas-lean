/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Homological.ContCohomology.ShortExact

/-!
# Short exact sequences of discrete topological representations

For topological representations of a topological group `G` whose three terms carry the discrete
topology, it suffices for `TopRep.ContShortExact` that the underlying sequence is algebraically
short exact and that every stabilizer on the middle term is open: an injective map between
discrete spaces is a topological embedding, every map out of a discrete space is continuous (so
any set-theoretic section of a surjection is a continuous section), and the action of `G` on a
discrete module is jointly continuous as soon as every point has an open stabilizer.
`TopRep.ContShortExact.of_discrete` records this; unlike the short exactness of cochains, it needs
no compactness of `G`. It covers every short exact sequence of discrete modules on which `G` acts
with open stabilizers, for instance discrete modules with a continuous action of a profinite group,
and among them the Kummer sequence `0 → A[m] → A → A → 0` of such a module `A` on which
multiplication by `m` is surjective.
-/

@[expose] public section

universe u v

open CategoryTheory Topology

variable {k : Type u} {G : Type v} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

namespace TopRep.ContShortExact

/-- Let `G` be a topological group and let `0 → X₁ → X₂ → X₃ → 0` be a short complex of
topological representations of `G` whose three terms carry the discrete topology. Suppose that
`X₁ → X₂` is injective, that every element
of `X₂` sent to `0` in `X₃` lies in the image of `X₁`, that `X₂ → X₃` is surjective, and that for
every `y` in `X₂` the set `{x : G | X₂.ρ x y = y}` of elements of `G` fixing `y` is open. Then the
complex satisfies `TopRep.ContShortExact`. No compactness of `G` is assumed; short exact sequences
of discrete modules with a continuous action of a profinite group are a special case, among them
the Kummer sequence `0 → A[m] → A → A → 0` of such a module `A` on which multiplication by `m` is
surjective. -/
theorem of_discrete {S : ShortComplex (TopRep k G)} [DiscreteTopology S.X₁]
    [DiscreteTopology S.X₂] [DiscreteTopology S.X₃] (hf : Function.Injective S.f)
    (hexact : ∀ y, S.g y = 0 → y ∈ Set.range S.f) (hg : Function.Surjective S.g)
    (hstab : ∀ y : S.X₂, IsOpen {x : G | S.X₂.ρ x y = y}) : ContShortExact S where
  isEmbedding_f := (IsClosedEmbedding.of_continuous_injective_isClosedMap
    continuous_of_discreteTopology hf fun _ _ ↦ isClosed_discrete _).isEmbedding
  exact := hexact
  exists_section := ⟨⟨Function.surjInv hg, continuous_of_discreteTopology⟩,
    Function.surjInv_eq hg⟩
  continuous_smul := by
    refine continuous_prod_of_discrete_right.2 fun y ↦ continuous_discrete_rng.2 fun z ↦ ?_
    refine isOpen_iff_forall_mem_open.2 fun x₀ hx₀ ↦ ⟨_, fun x hx ↦ ?_,
      (hstab y).preimage (continuous_const_mul x₀⁻¹), ?_⟩
    · have hx : S.X₂.ρ (x₀⁻¹ * x) y = y := hx
      have hx₀ : S.X₂.ρ x₀ y = z := hx₀
      change S.X₂.ρ x y = z
      calc S.X₂.ρ x y = S.X₂.ρ x₀ (S.X₂.ρ (x₀⁻¹ * x) y) := by
            rw [ContRepresentation.apply_apply, mul_inv_cancel_left]
        _ = z := by rw [hx, hx₀]
    · change S.X₂.ρ (x₀⁻¹ * x₀) y = y
      simp

end TopRep.ContShortExact
