/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.DeckTransformations
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# The deck group of a covering as a normalizer quotient

For a path-connected covering of a locally path-connected space, the deck group is the quotient
of the normalizer of the fundamental group image by the image itself. In particular, the image
subgroup need not be normal in the fundamental group of the base.

The normalizer carries a homomorphism to the ordinary deck group under composition. We use the
inverse loop when evaluating its deck transformation at the chosen point, since the monodromy
permutations act on the left and commute with deck transformations.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §1.3,
  Proposition 1.39(b), p. 71. Page numbers here are those of that edition.
-/

public section

open Function Set Topology

noncomputable section

namespace IsCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
variable (hp : IsCoveringMap p) {x : X}

namespace DeckNormalizer

private abbrev H (e : p ⁻¹' {x}) := (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.2).range
private abbrev N (e : p ⁻¹' {x}) : Subgroup (FundamentalGroup X x) := Subgroup.normalizer (H hp e)

-- Work on an open sheet, then include its path-connected neighbourhoods in the total space.
private lemma locallyPathConnectedSpace_of_localHomeomorph [LocallyPathConnectedSpace X]
    (h : IsLocalHomeomorph p) : LocallyPathConnectedSpace E := by
  refine locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.mpr fun e U hU heU ↦ ?_
  obtain ⟨φ, heφ, _⟩ := h e
  have := φ.open_target.locallyPathConnectedSpace
  have := φ.toHomeomorphSourceTarget.symm.locallyPathConnectedSpace
  let e' : φ.source := ⟨e, heφ⟩
  let V := (Subtype.val ⁻¹' U : Set φ.source)
  have hV : IsOpen V := hU.preimage continuous_subtype_val
  have hmem : e' ∈ pathComponentIn V e' := mem_pathComponentIn_self heU
  have hpc := (isPathConnected_pathComponentIn (show e' ∈ V from heU)).image
    (continuous_subtype_val (p := fun z ↦ z ∈ φ.source))
  have hopen := φ.open_source.isOpenMap_subtype_val _ (hV.pathComponentIn e')
  apply Filter.mem_of_superset (hopen.mem_nhds ⟨e', hmem, rfl⟩)
  exact hpc.subset_pathComponentIn ⟨e', hmem, rfl⟩
    (Set.image_subset_iff.mpr pathComponentIn_subset)

private lemma range_eq_stabilizer (e : p ⁻¹' {x}) :
    let := hp.fundamentalGroupMulAction x
    H hp e = MulAction.stabilizer (FundamentalGroup X x) e := by
  let := hp.fundamentalGroupMulAction x
  ext γ
  exact hp.mem_range_mapOfEq_iff_monodromy_eq e γ

private lemma normalizes_iff [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    (e : p ⁻¹' {x}) (γ : FundamentalGroup X x) :
    γ ∈ N hp e ↔ ∃ g : deck p, g • (e : E) = hp.monodromy γ.asHom e := by
  let := hp.fundamentalGroupMulAction x
  change γ ∈ N hp e ↔ ∃ g : deck p, g • (e : E) = (↑(γ • e) : E)
  rw [hp.exists_deck_smul_eq_iff e (γ • e), Subgroup.mem_normalizer_iff_map_conj_eq]
  change _ ↔ H hp e = H hp (γ • e)
  rw [range_eq_stabilizer, range_eq_stabilizer, MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  exact eq_comm

variable [PathConnectedSpace E] [LocallyPathConnectedSpace E] (e : p ⁻¹' {x})

private def representative (γ : N hp e) : deck p :=
  ((normalizes_iff hp e (γ : FundamentalGroup X x)⁻¹).mp ((N hp e).inv_mem γ.2)).choose

private lemma representative_smul (γ : N hp e) : representative hp e γ • (e : E) =
    hp.monodromy ((γ : FundamentalGroup X x)⁻¹).asHom e := by
  exact ((normalizes_iff hp e (γ : FundamentalGroup X x)⁻¹).mp ((N hp e).inv_mem γ.2)).choose_spec

private def normalizerHom : N hp e →* deck p where
  toFun := representative hp e
  map_one' := by
    apply hp.deck_eq_of_smul_eq (e := (e : E))
    let := hp.fundamentalGroupMulAction x
    calc
      _ = ((((1 : FundamentalGroup X x)⁻¹) • e : p ⁻¹' {x}) : E) := representative_smul hp e 1
      _ = _ := by simp
  map_mul' γ δ := by
    apply hp.deck_eq_of_smul_eq (e := (e : E))
    let := hp.fundamentalGroupMulAction x
    have hγ : representative hp e γ • (e : E) = ((γ : FundamentalGroup X x)⁻¹ • e : p ⁻¹' {x}) :=
      representative_smul hp e γ
    have hδ := representative_smul hp e δ
    rw [mul_smul, hδ, representative_smul, ← hp.monodromy_deck_smul]
    change (((((γ : FundamentalGroup X x) * δ)⁻¹) • e : p ⁻¹' {x}) : E) = _
    rw [mul_inv_rev, mul_smul]
    congr 2
    exact Subtype.ext hγ.symm

private lemma normalizerHom_surjective : Surjective (normalizerHom hp e) := by
  intro g
  let e' : p ⁻¹' {x} := ⟨g • (e : E), (deck.proj_smul g _).trans e.2⟩
  obtain ⟨c, hc⟩ := hp.exists_monodromy_eq e e'
  let γ : FundamentalGroup X x := .of c
  have hg : g • (e : E) = hp.monodromy γ.asHom e := congrArg Subtype.val hc.symm
  have hN := (normalizes_iff hp e γ).mpr ⟨g, hg⟩
  refine ⟨⟨γ⁻¹, (N hp e).inv_mem hN⟩, hp.deck_eq_of_smul_eq (e := (e : E)) ?_⟩
  exact (representative_smul hp e _).trans (by simpa using hg.symm)

private lemma normalizerHom_ker : (normalizerHom hp e).ker = (H hp e).subgroupOf (N hp e) := by
  ext γ
  change representative hp e γ = 1 ↔ (γ : FundamentalGroup X x) ∈ H hp e
  rw [← Subgroup.inv_mem_iff, hp.mem_range_mapOfEq_iff_monodromy_eq]
  constructor
  · intro h
    exact Subtype.ext (by simpa [h] using (representative_smul hp e γ).symm)
  · intro h
    apply hp.deck_eq_of_smul_eq (e := (e : E))
    simpa [h] using representative_smul hp e γ

end DeckNormalizer

open DeckNormalizer

variable [PathConnectedSpace E] [LocallyPathConnectedSpace X] (e : p ⁻¹' {x})

/-- **Deck group of a covering.** Let $p : E \to X$ be a covering map with $E$ path-connected
and $X$ locally path-connected. Choose $x \in X$ and $e \in p^{-1}(x)$. If $H$ is the image of
$p_* : \pi_1(E,e) \to \pi_1(X,x)$ and $N(H)$ is its normalizer in $\pi_1(X,x)$, then there is a
group isomorphism $N(H)/H \cong \operatorname{Deck}(p)$, where the deck group consists of the
homeomorphisms of $E$ preserving $p$, with composition as multiplication.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Proposition 1.39(b), p. 71, stated there with $X$ also path-connected. -/
def normalizerQuotientMulEquivDeck :
    let H := (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.2).range
    (Subgroup.normalizer H ⧸ H.subgroupOf (Subgroup.normalizer H)) ≃* deck p := by
  have := locallyPathConnectedSpace_of_localHomeomorph hp.isLocalHomeomorph
  exact (QuotientGroup.quotientMulEquivOfEq (normalizerHom_ker hp e).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (normalizerHom_surjective hp e))

/-- **Action of a normalizer coset on the basepoint.** For a covering map $p : E \to X$ with $E$
path-connected and $X$ locally path-connected, fix $e$ over $x$ and set $H=p_*\pi_1(E,e)$.
If $γ$ belongs to the normalizer of $H$ in $\pi_1(X,x)$, the deck transformation associated to
the coset of $γ$ sends $e$ to the endpoint of the lift of $γ^{-1}$ from $e$. Here monodromy acts
on the left and the deck group uses composition.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Proposition 1.39(b), p. 71, for path-connected base and total space,
with the base locally path-connected. Hatcher composes loop classes in traversal order. -/
theorem normalizerQuotientMulEquivDeck_mk_smul
    (γ : Subgroup.normalizer ((FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.2).range :
      Set (FundamentalGroup X x))) :
    hp.normalizerQuotientMulEquivDeck e (QuotientGroup.mk γ) • (e : E) =
      hp.monodromy ((γ : FundamentalGroup X x)⁻¹).asHom e := by
  have := locallyPathConnectedSpace_of_localHomeomorph hp.isLocalHomeomorph
  exact representative_smul hp e γ

end IsCoveringMap
