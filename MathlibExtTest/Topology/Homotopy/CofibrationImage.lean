/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.CofibrationImage
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.Algebra.Module.LocallyConvex

open ContinuousMap Set Topology TopologicalSpace unitInterval

universe u v w

-- Reconstruct an extension on a genuine disjoint union, including the untouched component.
private def leftSummand (A : Type u) (B : Type v) [TopologicalSpace A] [TopologicalSpace B] :
    C(A, A ⊕ B) := ⟨Sum.inl, continuous_inl⟩

private theorem leftSummand_cofibration (A : Type u) (B : Type v)
    [TopologicalSpace A] [TopologicalSpace B] : (leftSummand A B).IsHurewiczCofibration := by
  intro Y _ f h h₀
  let k : C(I × B, Y) := ⟨fun p ↦ f (.inr p.2), f.continuous.comp
    (continuous_inr.comp continuous_snd)⟩
  let g : C((I × A) ⊕ (I × B), Y) :=
    ⟨Sum.elim h k, continuous_sum_dom.mpr ⟨h.continuous, k.continuous⟩⟩
  let e : I × (A ⊕ B) ≃ₜ (I × A) ⊕ (I × B) := Homeomorph.prodSumDistrib
  refine ⟨g.comp ⟨e, e.continuous⟩, ?_, fun _ _ ↦ rfl⟩
  rintro (a | b)
  · exact h₀ a
  · rfl

-- The established subspace predicate applies to the exact image, even for different universes.
example (A : Type u) (B : Type v) [TopologicalSpace A] [TopologicalSpace B] :
    (range (leftSummand A B)).HasHomotopyExtensionProperty.{max u v, max u v} :=
  (IsHurewiczCofibration.iff_range.mp (leftSummand_cofibration A B)).2

-- A homotopy defined on the first summand may take values in a space in a third universe.
example (A : Type u) (B : Type v) (Z : Type w) [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Z] (g : C(A ⊕ B, Z)) (h : C(I × A, Z))
    (hh : ∀ a, h (0, a) = g (.inl a)) :
    ∃ H : C(I × (A ⊕ B), Z), (∀ b, H (0, b) = g b) ∧ ∀ t a, H (t, .inl a) = h (t, a) :=
  (leftSummand_cofibration A B).extend g h hh

-- Contractibility makes the inverse global; applying it to the relation between the two
-- endpoints of the interval cannot identify them.
example (Y : Type u) [TopologicalSpace Y] (i : C(I, Y)) (hi : i.IsHurewiczCofibration) :
    ∃ r : C(Y, I), r (i 0) = 0 ∧ r (i 1) = 1 := by
  have : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨r, hr⟩ := hi.exists_leftInverse_of_contractible
  exact ⟨r, hr 0, hr 1⟩

-- Even a continuous bijection can fail the test: put the indiscrete topology on the target
-- copy of the two-point discrete space. Its range is the whole target, but it is not an embedding.
example : letI : TopologicalSpace (ULift.{0} Bool) := ⊤
    ∃ i : C(Bool, ULift.{0} Bool), Function.Bijective i ∧ ¬i.IsHurewiczCofibration := by
  let : TopologicalSpace (ULift.{0} Bool) := ⊤
  let i : C(Bool, ULift.{0} Bool) := ⟨ULift.up, continuous_of_discreteTopology⟩
  have hbij : Function.Bijective i := Equiv.ulift.symm.bijective
  refine ⟨i, hbij, fun hi ↦ ?_⟩
  have hopen := (isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨hi.isEmbedding, hbij.surjective⟩).isOpenMap {false} (isOpen_discrete _)
  rcases (TopologicalSpace.isOpen_top_iff _).mp hopen with hempty | hfull
  · have hm : i false ∈ i '' {false} := ⟨false, rfl, rfl⟩
    rw [hempty] at hm
    exact hm
  · have hm : i true ∈ i '' {false} := hfull ▸ trivial
    obtain ⟨b, hb, hbt⟩ := hm
    exact Bool.false_ne_true ((Set.mem_singleton_iff.mp hb).symm.trans (hbij.injective hbt))

-- This is a closed embedding with compact source, but it is not a cofibration. The
-- neighbourhood retraction would make the Cantor space locally connected, hence discrete.
example : IsClosed cantorSet ∧
    ¬ (⟨Subtype.val, continuous_subtype_val⟩ : C(cantorSet, ℝ)).IsHurewiczCofibration := by
  refine ⟨isClosed_cantorSet, fun h ↦ ?_⟩
  obtain ⟨V, j, r, _, hr⟩ := h.exists_neighborhood_leftInverse
  have : LocallyConnectedSpace V := V.2.locallyConnectedSpace
  have hq : IsQuotientMap r := IsQuotientMap.of_comp j.continuous r.continuous
    (show IsQuotientMap (r ∘ j) by rw [show ⇑r ∘ ⇑j = id from funext hr]; exact .id)
  have : LocallyConnectedSpace cantorSet := hq.isCoinducing.locallyConnectedSpace
  have : LocallyConnectedSpace (ℕ → Bool) :=
    cantorSetHomeomorphNatToBool.isQuotientMap.isCoinducing.locallyConnectedSpace
  have : DiscreteTopology (ℕ → Bool) := discreteTopology_iff_isOpen_singleton.mpr fun x ↦ by
    simpa only [connectedComponent_eq_singleton] using isOpen_connectedComponent (x := x)
  exact (not_finite_iff_infinite.mpr (inferInstance : Infinite (ℕ → Bool)))
    finite_of_compact_of_discrete
