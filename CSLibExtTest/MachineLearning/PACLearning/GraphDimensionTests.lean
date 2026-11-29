/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PACLearning.GraphDimension

/-!
# Tests for graph dimension

The six unequal ternary labelings of two points G-shatter both points. The empty
and singleton classes have dimension zero; all Boolean labelings of `ℕ` give
infinite graph dimension. The Boolean equality classifiers are also tested directly
on sets of labeled points.
-/

namespace CSLibExtTest.MachineLearning.PACLearning

open Cslib.MachineLearning.PACLearning

private def hexagon : ConceptClass Bool (Fin 3) := {c | c false ≠ c true}

-- With reference `(0, 1)`, the four agreement sets are witnessed by
-- `(0, 1)`, `(0, 2)`, `(2, 1)`, and `(1, 0)` respectively.
private theorem hexagon_agrees (B : Set Bool) :
    ∃ c ∈ hexagon, ∀ x : Bool, c x = (if x then 1 else 0) ↔ x ∈ B := by
  by_cases h₀ : false ∈ B <;> by_cases h₁ : true ∈ B
  · refine ⟨fun x => if x then 1 else 0, by simp [hexagon], fun x => ?_⟩
    cases x <;> simp [h₀, h₁]
  · refine ⟨fun x => if x then 2 else 0, by simp [hexagon], fun x => ?_⟩
    cases x <;> simp [h₀, h₁]
  · refine ⟨fun x => if x then 1 else 2, by simp [hexagon], fun x => ?_⟩
    cases x <;> simp [h₀, h₁]
  · refine ⟨fun x => if x then 0 else 1, by simp [hexagon], fun x => ?_⟩
    cases x <;> simp [h₀, h₁]

example : graphDim hexagon = 2 := by
  apply le_antisymm
  · refine graphDim_le_iff.mpr fun W _ => ?_
    exact_mod_cast (show W.card ≤ 2 by simpa using Finset.card_le_univ W)
  · by_contra! h
    have hle := graphDim_le_iff.mp (le_refl (graphDim hexagon)) Finset.univ
      ⟨fun x => if x then 1 else 0, fun B _ => by
        obtain ⟨c, hc, he⟩ := hexagon_agrees B
        exact ⟨c, hc, fun x _ => he x⟩⟩
    exact (not_le_of_gt h) (by simpa using hle)

example : graphDim (∅ : ConceptClass Bool (Fin 3)) = 0 := by
  refine le_antisymm (graphDim_le_iff.mpr fun W ⟨_, hf⟩ => ?_) zero_le
  obtain ⟨c, hc, _⟩ := hf (↑W) Set.Subset.rfl
  exact (Set.notMem_empty c hc).elim

example : graphDim ({fun _ : Bool => (0 : Fin 3)} : ConceptClass Bool (Fin 3)) = 0 := by
  refine le_antisymm (graphDim_le_iff.mpr fun W ⟨f, hf⟩ => ?_) zero_le
  by_cases hW : W = ∅
  · simp [hW]
  · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hW
    obtain ⟨c, hc, hfull⟩ := hf (↑W) Set.Subset.rfl
    obtain ⟨c', hc', hempty⟩ := hf ∅ (Set.empty_subset _)
    have hcx : c x = f x := (hfull x hx).mpr hx
    have hn : c' x ≠ f x := fun he => Set.notMem_empty x ((hempty x hx).mp he)
    rw [Set.mem_singleton_iff.mp hc] at hcx
    rw [Set.mem_singleton_iff.mp hc'] at hn
    exact (hn hcx).elim

example : graphDim (Set.univ : ConceptClass ℕ Bool) = ⊤ := by
  classical
  apply top_unique
  rw [← ENat.iSup_natCast]
  refine iSup_le fun n => ?_
  have h := graphDim_le_iff.mp (le_refl (graphDim (Set.univ : ConceptClass ℕ Bool)))
    (Finset.range n) ⟨fun _ => true, fun B _ =>
      ⟨fun x => decide (x ∈ B), Set.mem_univ _, fun x _ => by simp⟩⟩
  simpa using h

-- The same four patterns occur on the two labeled points of the reference graph.
open scoped Classical in
example : SetShatters
    ((fun c (p : Bool × Fin 3) => decide (c p.1 = p.2)) '' hexagon)
    {(false, 0), (true, 1)} := by
  intro B hB
  let f : Bool → Fin 3 := fun x => if x then 1 else 0
  obtain ⟨c, hc, he⟩ := hexagon_agrees ((fun x : Bool => (x, f x)) ⁻¹' B)
  refine ⟨_, ⟨c, hc, rfl⟩, Set.ext fun p => ?_⟩
  have hlabel (hp : p ∈ ({(false, 0), (true, 1)} : Set (Bool × Fin 3))) : p.2 = f p.1 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl <;> rfl
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hp⟩
    have hpB : (p.1, f p.1) ∈ B := (he p.1).mp (h.trans (hlabel hp))
    rwa [← hlabel hp] at hpB
  · intro hp
    have heq := (he p.1).mpr (by
      change (p.1, f p.1) ∈ B
      rwa [← hlabel (hB hp)])
    exact ⟨heq.trans (hlabel (hB hp)).symm, hB hp⟩

-- Independently, two different labels at one point cannot both be marked positive.
open scoped Classical in
example : ¬ SetShatters
    ((fun c (p : Bool × Fin 3) => decide (c p.1 = p.2)) '' hexagon)
    {(false, 0), (false, 1)} := by
  intro h
  obtain ⟨_, ⟨c, _, rfl⟩, he⟩ := h _ Set.Subset.rfl
  have h0 := Set.ext_iff.mp he (false, (0 : Fin 3))
  have h1 := Set.ext_iff.mp he (false, (1 : Fin 3))
  simp at h0 h1
  rw [h0] at h1
  exact (by decide : (0 : Fin 3) ≠ 1) h1

-- The two Boolean labelings of a one-point domain realize both agreement patterns.
example : graphDim (Set.univ : ConceptClass Unit Bool) = 1 := by
  classical
  apply le_antisymm
  · refine graphDim_le_iff.mpr fun W _ => ?_
    exact_mod_cast (show W.card ≤ 1 by simpa using Finset.card_le_univ W)
  · have h := graphDim_le_iff.mp (le_refl (graphDim (Set.univ : ConceptClass Unit Bool)))
      {()} ⟨fun _ => true, fun B _ =>
        ⟨fun x => decide (x ∈ B), Set.mem_univ _, fun x _ => by simp⟩⟩
    simpa using h

-- Independently compute CSLib's binary VC dimension from the positive traces.
example : vcDim (Set.univ : ConceptClass Unit Bool) = 1 := by
  classical
  have hs : SetShatters (Set.univ : ConceptClass Unit Bool) ↑({()} : Finset Unit) := by
    intro B hB
    refine ⟨fun x => decide (x ∈ B), Set.mem_univ _, Set.ext fun x => ?_⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq]
    exact ⟨And.left, fun hx => ⟨hx, hB hx⟩⟩
  have h1 : (1 : ℕ) ∈ {n : ℕ | ∃ W : Finset Unit,
      W.card = n ∧ SetShatters (Set.univ : ConceptClass Unit Bool) ↑W} :=
    ⟨{()}, Finset.card_singleton (), hs⟩
  have hbound (W : Finset Unit) : W.card ≤ 1 := by simpa using Finset.card_le_univ W
  have hfin : HasFiniteVCDim (Set.univ : ConceptClass Unit Bool) :=
    hasFiniteVCDim_iff.mpr ⟨1, fun W _ => hbound W⟩
  unfold vcDim
  refine le_antisymm (csSup_le ⟨1, h1⟩ ?_) (le_csSup hfin h1)
  rintro _ ⟨W, rfl, _⟩
  exact hbound W

-- A client can convert to the canonical VC dimension for Boolean labels.
example : graphDim (Set.univ : ConceptClass Unit Bool) =
    (vcDim (Set.univ : ConceptClass Unit Bool) : ℕ∞) :=
  graphDim_bool_eq_vcDim (hasFiniteVCDim_iff.mpr ⟨1, fun W _ => by
    simpa using Finset.card_le_univ W⟩)

end CSLibExtTest.MachineLearning.PACLearning
