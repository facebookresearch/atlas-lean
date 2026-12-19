/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.EdgeSumParsimony
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! A diamond network: the two parents of the reticulation have different states. -/

open Phylogenetics.EdgeSumParsimony

private def diamond : Network (Fin 6) where
  parent := ![none, none, some 0, some 0, some 1, some 2]
  retic := {2}
  other := fun _ => some 1
  different := by rintro ⟨r, hr⟩; simp at hr; subst r; decide +revert
  rank := fun v => v.elim 0 (fun w => w.succ)
  parent_lt := by intro w; fin_cases w <;> decide
  other_lt := by rintro ⟨r, hr⟩; simp at hr; subst r; decide +revert

private theorem other_diamond (r : diamond.retic) : diamond.other r = some 1 := rfl

private def labeling (v : Option (Fin 6)) : Bool := v == some 1 || v == some 4
private def character (l : {v // diamond.IsLeaf v}) : Bool := labeling l.val
private def extension (v : Option (Fin 6)) : diamond.State character v :=
  ⟨labeling v, fun _ => rfl⟩
private def cost (a b : Bool) : ℝ := if a = b then 0 else if a then 7 else 2

private lemma sum_retic (f : diamond.retic → ℝ) : (∑ r, f r) = f ⟨2, by decide⟩ := by
  apply Finset.sum_eq_single_of_mem _ (Finset.mem_univ _)
  intro b _ h
  exact (h (Subtype.ext (by simpa [diamond] using b.property))).elim

-- The two edges into vertex 2 charge from their respective parents. A wrong orientation changes
-- the answer. Giving the second parent a separate copy drops its charge from seven to zero.
example : diamond.hardwiredCost character cost extension = 9 := by
  classical
  rw [Network.hardwiredCost, Network.splitCost, sum_retic, Fin.sum_univ_six]
  simp only [other_diamond]
  norm_num [diamond, cost, extension, labeling]

example : diamond.splitCost character cost extension (fun _ => true) = 2 := by
  classical
  rw [Network.splitCost, sum_retic, Fin.sum_univ_six]
  simp only [other_diamond]
  norm_num [diamond, cost, extension, labeling]

-- Selecting the second incoming edge changes the parent in the spanning tree.
example : diamond.switchedParent (fun _ => true) 2 = some 1 := by decide
example : diamond.switchedParent (fun _ => false) 2 = some 0 := by decide

-- Suppression joins the endpoints, not two differently scored pieces of the path.
private def chain : Network (Fin 2) where
  parent := ![none, some 0]
  retic := ∅
  other := fun r => (Finset.notMem_empty _ r.property).elim
  different := fun r => (Finset.notMem_empty _ r.property).elim
  rank := fun v => v.elim 0 (fun w => w.succ)
  parent_lt := by intro w; fin_cases w <;> decide
  other_lt := fun r => (Finset.notMem_empty _ r.property).elim

example (s : chain.retic → Bool) :
    (none, some 1) ∈ chain.displayedEdges s ∧ (none, some 0) ∉ chain.displayedEdges s := by
  classical
  have a : (chain.switching s).Adj none (some 0) :=
    ⟨0, rfl, by simp [Network.switchedParent, chain]⟩
  have b : (chain.switching s).Adj (some 0) (some 1) :=
    ⟨1, rfl, by simp [Network.switchedParent, chain]⟩
  have leaf : chain.IsLeaf (some 1) := by
    refine ⟨?_, fun r => (Finset.notMem_empty _ r.property).elim⟩
    intro w; fin_cases w <;> decide
  have liveTip : chain.live s (some 1) := ⟨_, leaf, .refl⟩
  have root : chain.kept s none := ⟨⟨_, leaf, (Relation.ReflTransGen.single a).tail b⟩, Or.inl rfl⟩
  have tip : chain.kept s (some 1) := by
    refine ⟨liveTip, Or.inr ?_⟩
    rintro ⟨_, ⟨⟨w, rfl, h⟩, _⟩, _⟩
    fin_cases w <;> simp [Network.switchedParent, chain] at h
  have mid : ¬ chain.kept s (some 0) := by
    rintro ⟨_, h | h⟩
    · cases h
    · apply h
      refine ⟨some 1, ⟨b, liveTip⟩, ?_⟩
      rintro _ ⟨⟨w, rfl, hw⟩, _⟩
      fin_cases w <;> simp_all [Network.switchedParent, chain]
  constructor
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, root, tip, some 0, a, .single ⟨mid, b⟩⟩
  · exact fun h => mid (Finset.mem_filter.mp h).2.2.1

-- A network with no reticulations has no conflicts, regardless of the real costs.
example {V S : Type*} [Fintype V] [DecidableEq V] [Finite S] [Nonempty S]
    (N : Network V) (h : N.retic = ∅) (χ : {v // N.IsLeaf v} → S) (C : S → S → ℝ) :
    N.lowerBound χ C = N.hardwiredScore χ C := by
  apply (N.optimal_of_no_conflict χ C ?_).1
  intro r
  have := r.property
  simp [h] at this
