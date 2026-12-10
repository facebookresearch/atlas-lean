/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.EnvyGraph
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the envy graph, most envious agents and envy-cycle rotation

Two agents and three goods, with additive valuations: agent `0` values the goods at `1`, `2` and
`4`, agent `1` at `3`, `1` and `1`. In the partial allocation `X = ({0}, {1})`, good `2` is
unallocated.
* Each agent envies the other, so `[0, 1]` is a directed cycle of the envy graph.
* The smallest envied subset of `insert 2 (X 1) = {1, 2}` has size `1`: agent `0` envies `{1}`,
  and nobody envies `∅`. Agent `0` is a most envious agent of `{1, 2}`, and agent `1` is not, as
  it values each good of `{1, 2}` at `1`, the value of its own bundle. So agent `0` champions good
  `2` with respect to agent `1`, and agent `1` does not.
* `X` is EFX, each bundle having one good, and its envy graph is not acyclic, so it has a directed
  cycle (`Digraph.exists_cycle_of_not_isAcyclic`), along which the rotation is EFX. Rotating along
  `[0, 1]` swaps the two bundles: by `rotate_spec` the result is EFX and both agents gain, and its
  envy graph has no arc, so it is acyclic.
* `exists_reflTransGen_isRotationStep` applies to `X`.
* The smallest envied size of a set that nobody envies, here the empty set, is `0`.
-/

namespace MathlibExtTest.GameTheory.FairDivision.EnvyGraph

open Finset
open scoped NNReal
open MathlibExt.GameTheory.FairDivision.PartialEFXAllocation
open MathlibExt.GameTheory.FairDivision.EnvyGraph

-- The weights of the goods for each agent.
def w : Fin 2 → Fin 3 → ℝ≥0 := ![![1, 2, 4], ![3, 1, 1]]

-- The additive valuations with these weights.
noncomputable def v : ValuationProfile (Fin 2) (Fin 3) :=
  ⟨fun i S => ∑ g ∈ S, w i g, fun i => Finset.sum_mono_set (w i), fun _ => sum_empty⟩

-- Agent `0` holds good `0` and agent `1` good `1`; good `2` is unallocated.
def X : PartialAllocation (Fin 2) (Fin 3) :=
  ⟨![{0}, {1}], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

theorem v_apply (i : Fin 2) (S : Finset (Fin 3)) : v.val i S = ∑ g ∈ S, w i g :=
  rfl

theorem formPerm_zero : [(0 : Fin 2), 1].formPerm 0 = 1 := by
  decide

theorem formPerm_one : [(0 : Fin 2), 1].formPerm 1 = 0 := by
  decide

-- Each agent envies the other.
theorem adj_zero_one : (envyGraph v X).Adj 0 1 := by
  change v.val 0 (X.val 0) < v.val 0 (X.val 1)
  simp [v_apply, w, X]

theorem adj_one_zero : (envyGraph v X).Adj 1 0 := by
  change v.val 1 (X.val 1) < v.val 1 (X.val 0)
  simp [v_apply, w, X]

-- `[0, 1]` is a directed cycle of the envy graph.
theorem cycle_zero_one :
    [(0 : Fin 2), 1].Nodup ∧ ∀ i ∈ [(0 : Fin 2), 1], (envyGraph v X).Adj i ([0, 1].formPerm i) := by
  refine ⟨by decide, fun i hi => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · rw [formPerm_zero]
    exact adj_zero_one
  · rw [formPerm_one]
    exact adj_one_zero

-- The smallest envied subset of `{1, 2}` has size `1`.
theorem minEnviedCard_one_two : minEnviedCard v X {1, 2} = 1 := by
  have h1 : 1 ∈ {n | ∃ Z ⊆ ({1, 2} : Finset (Fin 3)), Z.card = n ∧
      ∃ k, v.val k (X.val k) < v.val k Z} :=
    ⟨{1}, by simp, by simp, 0, by simp [v_apply, w, X]⟩
  refine le_antisymm (Nat.sInf_le h1) (Nat.one_le_iff_ne_zero.2 fun h0 => ?_)
  rcases Nat.sInf_eq_zero.1 h0 with ⟨Z, -, hZ, k, hk⟩ | hempty
  · rw [Finset.card_eq_zero.1 hZ, v.property.2 k] at hk
    exact absurd hk (by simp)
  · rw [hempty] at h1
    exact h1

-- Agent `0` is a most envious agent of `{1, 2}`.
theorem isMostEnviousAgent_zero : IsMostEnviousAgent v X {1, 2} 0 :=
  ⟨⟨0, by simp [v_apply, w, X]; norm_num⟩, {1}, by simp, by rw [minEnviedCard_one_two]; simp,
    by simp [v_apply, w, X]⟩

-- Agent `1` is not: it values each good of `{1, 2}` at the value of its own bundle.
theorem not_isMostEnviousAgent_one : ¬ IsMostEnviousAgent v X {1, 2} 1 := by
  rintro ⟨-, Z, hZS, hcard, hlt⟩
  rw [minEnviedCard_one_two] at hcard
  obtain ⟨g, rfl⟩ := Finset.card_eq_one.1 hcard
  have hg : g ∈ ({1, 2} : Finset (Fin 3)) := hZS (mem_singleton_self g)
  fin_cases g <;> simp_all [v_apply, w, X]

theorem unallocatedPool_X : unallocatedPool X = {2} := by
  ext g
  fin_cases g <;> simp [unallocatedPool, X]

theorem insert_two : insert 2 (X.val 1) = {1, 2} := by
  simp [X, Finset.pair_comm]

-- Agent `0` champions good `2` with respect to agent `1`, and agent `1` does not.
example : Champions v X 0 1 2 := by
  refine ⟨by simp [unallocatedPool_X], ?_⟩
  rw [insert_two]
  exact isMostEnviousAgent_zero

example : ¬ Champions v X 1 1 2 := by
  rintro ⟨-, h⟩
  rw [insert_two] at h
  exact not_isMostEnviousAgent_one h

-- `X` is EFX: removing the good of a one-good bundle leaves the empty bundle.
theorem X_efx : (partialEFXPredicate v X).1 := by
  refine (partialEFXPredicate v X).2.2 fun i j g hg => ?_
  fin_cases j <;> simp only [X] at hg <;> simp [Finset.mem_singleton.1 hg, X, v.property.2]

-- Rotating along `[0, 1]` keeps EFX and makes both agents strictly better off.
example : (partialEFXPredicate v (rotate X [0, 1])).1 ∧
    v.val 0 (X.val 0) < v.val 0 ((rotate X [0, 1]).val 0) ∧
    v.val 1 (X.val 1) < v.val 1 ((rotate X [0, 1]).val 1) := by
  obtain ⟨h1, -, h3, -, -⟩ := rotate_spec X_efx cycle_zero_one
  exact ⟨h1, h3 0 (by simp), h3 1 (by simp)⟩

-- So the envy graph of `X` is not acyclic: agent `0` reaches itself through agent `1`.
theorem not_isAcyclic_X : ¬ (envyGraph v X).IsAcyclic := fun h =>
  h 0 (Relation.TransGen.tail (Relation.TransGen.single adj_zero_one) adj_one_zero)

-- Hence it has a directed cycle, along which `rotate_spec` applies.
example : ∃ c : List (Fin 2), c ≠ [] ∧ (partialEFXPredicate v (rotate X c)).1 := by
  obtain ⟨c, hne, hc⟩ := (envyGraph v X).exists_cycle_of_not_isAcyclic not_isAcyclic_X
  exact ⟨c, hne, (rotate_spec X_efx hc).1⟩

-- After the rotation, nobody envies anybody, so the envy graph is acyclic.
theorem not_adj_rotate : ∀ i j : Fin 2, ¬ (envyGraph v (rotate X [0, 1])).Adj i j := by
  have h0 : (rotate X [0, 1]).val 0 = X.val 1 := by rw [rotate_val, formPerm_zero]
  have h1 : (rotate X [0, 1]).val 1 = X.val 0 := by rw [rotate_val, formPerm_one]
  have key : ∀ i j : Fin 2,
      ¬ v.val i ((rotate X [0, 1]).val i) < v.val i ((rotate X [0, 1]).val j) := by
    simp only [Fin.forall_fin_two, h0, h1]
    simp [v_apply, w, X]
  exact key

example : (envyGraph v (rotate X [0, 1])).IsAcyclic := fun i h => by
  obtain ⟨j, hj, -⟩ := Relation.TransGen.head'_iff.1 h
  exact not_adj_rotate i j hj

-- From `X`, rotations reach an EFX allocation with an acyclic envy graph.
example : ∃ Y, Relation.ReflTransGen (IsRotationStep v) X Y ∧ (partialEFXPredicate v Y).1 ∧
    (envyGraph v Y).IsAcyclic ∧ ∀ i, v.val i (X.val i) ≤ v.val i (Y.val i) :=
  exists_reflTransGen_isRotationStep X_efx

-- The smallest envied size is `0` for a set that nobody envies, here the empty set.
example : minEnviedCard v X ∅ = 0 := by
  refine Nat.sInf_eq_zero.2 (Or.inr (Set.eq_empty_of_forall_notMem fun n hn => ?_))
  obtain ⟨Z, hZ, -, k, hk⟩ := hn
  rw [Finset.subset_empty.1 hZ, v.property.2 k] at hk
  exact absurd hk (by simp)

end MathlibExtTest.GameTheory.FairDivision.EnvyGraph
