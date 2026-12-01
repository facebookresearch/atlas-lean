/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Instances.ZMultiples
public import MathlibExt.Topology.Covering.DeckTransformations

/-!
# Tests for deck transformations of normal and universal coverings

These examples identify the fundamental group of the circle `ℝ ⧸ ℤ` with the opposite of the deck
group of `ℝ → ℝ ⧸ ℤ`, and apply the normality criterion and the quotient description to an
abstract covering map.
-/

@[expose] public section

namespace MathlibExtTest.Topology.Covering.DeckTransformations

-- The fundamental group of the circle is the opposite of the deck group of its universal cover.
noncomputable example :
    FundamentalGroup (AddCircle (1 : ℝ)) 0 ≃* (deck ((↑) : ℝ → AddCircle (1 : ℝ)))ᵐᵒᵖ :=
  have : SimplyConnectedSpace ℝ := SimplyConnectedSpace.ofContractible ℝ
  (AddCircle.isCoveringMap_coe (p := (1 : ℝ))).fundamentalGroupMulEquivDeck
    QuotientAddGroup.mk_surjective ⟨0, by simp⟩

-- The deck group of `ℝ → ℝ ⧸ ℤ` acts transitively on fibers, freely.
example (s t : ℝ) (h : (s : AddCircle (1 : ℝ)) = t) :
    ∃! g : deck ((↑) : ℝ → AddCircle (1 : ℝ)), g • s = t := by
  have : SimplyConnectedSpace ℝ := SimplyConnectedSpace.ofContractible ℝ
  have hp := AddCircle.isCoveringMap_coe (p := (1 : ℝ))
  obtain ⟨g, hg⟩ := hp.exists_deck_smul_eq h
  exact ⟨g, hg, fun g' hg' ↦ hp.deck_eq_of_smul_eq (hg'.trans hg.symm)⟩

-- Hence `ℝ → ℝ ⧸ ℤ` is a quotient covering map for its deck group.
example : IsQuotientCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ))
    (deck ((↑) : ℝ → AddCircle (1 : ℝ))) := by
  have : SimplyConnectedSpace ℝ := SimplyConnectedSpace.ofContractible ℝ
  have hp := AddCircle.isCoveringMap_coe (p := (1 : ℝ))
  exact hp.isQuotientCoveringMap_deck_iff.2
    ⟨QuotientAddGroup.mk_surjective, fun _ _ h ↦ hp.exists_deck_smul_eq h⟩

-- The deck transformation of a loop class sends `0` to the endpoint of the lift of the loop.
example (γ : FundamentalGroup (AddCircle (1 : ℝ)) 0) :
    have : SimplyConnectedSpace ℝ := SimplyConnectedSpace.ofContractible ℝ
    have hp := AddCircle.isCoveringMap_coe (p := (1 : ℝ))
    (hp.fundamentalGroupMulEquivDeck QuotientAddGroup.mk_surjective ⟨0, by simp⟩ γ).unop •
        (0 : ℝ) = hp.monodromy γ.asHom ⟨0, by simp⟩ :=
  have : SimplyConnectedSpace ℝ := SimplyConnectedSpace.ofContractible ℝ
  (AddCircle.isCoveringMap_coe (p := (1 : ℝ))).fundamentalGroupMulEquivDeck_smul _ _ γ

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [PathConnectedSpace E]
  [LocallyPathConnectedSpace E] {p : E → X}

-- For a covering with normal subgroup `p_* π₁(E, e)`, deck transformations exist between any two
-- points of a fiber, and `π₁(X, x) ⧸ p_* π₁(E, e)` is the opposite of the deck group.
example (hp : IsCoveringMap p) {x : X} (e : p ⁻¹' {x})
    (hN : (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.2).range.Normal) (e₁ e₂ : E)
    (h : p e₁ = p e₂) : ∃ g : deck p, g • e₁ = e₂ :=
  (hp.forall_exists_deck_smul_eq_iff_normal e).2 hN e₁ e₂ h

noncomputable example (hp : IsCoveringMap p) (hsurj : Function.Surjective p) {x : X}
    (e : p ⁻¹' {x}) [(FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.2).range.Normal] :
    FundamentalGroup X x ⧸ (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.2).range ≃*
      (deck p)ᵐᵒᵖ :=
  hp.quotientRangeMulEquivDeck hsurj e

-- Points of a fiber related by a deck transformation have the same image subgroup.
example (hp : IsCoveringMap p) {x : X} (e : p ⁻¹' {x}) (g : deck p) :
    (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ e.2).range =
      (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩
        ((deck.proj_smul g (e : E)).trans e.2)).range :=
  (hp.exists_deck_smul_eq_iff e ⟨g • (e : E), (deck.proj_smul g (e : E)).trans e.2⟩).1 ⟨g, rfl⟩

end MathlibExtTest.Topology.Covering.DeckTransformations
