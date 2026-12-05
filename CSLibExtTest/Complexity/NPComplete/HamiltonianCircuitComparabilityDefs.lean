/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitComparabilityDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitComparability

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
open ComparabilityGraphSandwich (IsComparabilityGraph)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : HamiltonianCycleUndirectedInstance) :
    hamiltonianCircuitComparabilityDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianCycleUndirectedFeasible i := by
  simp [hamiltonianCircuitComparabilityDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : HamiltonianCycleUndirectedInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2) :=
  SimpleGraph.fromRel_adj _ _ _

/-- The triangle `0 - 1 - 2 - 0`. -/
private abbrev triangle : HamiltonianCycleUndirectedInstance := (3, [(0, 1), (1, 2), (2, 0)])

/-- The triangle is a complete graph. -/
private theorem triangle_graph : Graph triangle = ⊤ := by
  ext u v
  rw [graph_adj, SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- A copy of the cycle graph visits every vertex of the complete graph on `Fin 3` once. -/
private theorem top_isHamiltonian_3 : (⊤ : SimpleGraph (Fin 3)).IsHamiltonian :=
  (SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (by simp)).2
    ⟨⟨⟨Fin.cast (Fintype.card_fin _), fun {a b} h => (SimpleGraph.top_adj _ _).2 fun e =>
      h.ne (Fin.cast_injective (Fintype.card_fin _) e)⟩, Fin.cast_injective (Fintype.card_fin _)⟩⟩

/-- The triangle has the Hamiltonian cycle `0, 1, 2, 0`. -/
private theorem triangle_feasible : HamiltonianCycleUndirectedFeasible triangle :=
  ⟨le_rfl, triangle_graph ▸ top_isHamiltonian_3⟩

/-- The path `0 - 1 - 2`. -/
private abbrev path : HamiltonianCycleUndirectedInstance := (3, [(0, 1), (1, 2)])

/-- The edge `{0, 1}` of the path is a bridge, so the path has no Hamiltonian cycle. -/
private theorem path_not_feasible : ¬ HamiltonianCycleUndirectedFeasible path := by
  rintro ⟨-, h⟩
  apply SimpleGraph.IsBridge.not_isHamiltonian (e := s(0, 1)) _ h
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨p⟩
  obtain ⟨d, -, h0, h1⟩ := p.exists_boundary_dart {0} rfl (by simp)
  have hd := d.adj
  rw [Set.mem_singleton_iff] at h0
  rw [h0] at hd
  revert hd h1
  generalize d.snd = w
  intro h1 hd
  simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, graph_adj] at hd
  fin_cases w <;> simp_all

/-- The triangle is the comparability graph of `<` on `Fin 3` and has a Hamiltonian cycle: the
decision problem accepts. -/
example : hamiltonianCircuitComparabilityDec (bitEncode triangle) = true := by
  have hw : WellFormed triangle :=
    ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide,
      triangle_graph ▸ ⟨(· < ·), inferInstance, fun u v => by simp [lt_or_lt_iff_ne]⟩⟩
  simp [hamiltonianCircuitComparabilityDec, bitDecode_bitEncode, hw, triangle_feasible]

/-- The path is the comparability graph of the order in which `0` and `2` lie below `1`, but it
has no Hamiltonian cycle: the decision problem rejects. -/
example : WellFormed path ∧ hamiltonianCircuitComparabilityDec (bitEncode path) = false := by
  have hc : IsComparabilityGraph (Graph path) := by
    refine ⟨fun u v => u ≠ 1 ∧ v = 1,
      { irrefl := fun a h => h.1 h.2, trans := fun a b c h h' => absurd h.2 h'.1 }, fun u v => ?_⟩
    rw [graph_adj]
    fin_cases u <;> fin_cases v <;> simp
  exact ⟨⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, hc⟩,
    by simp [hamiltonianCircuitComparabilityDec, bitDecode_bitEncode, path_not_feasible]⟩

/-- The cycle `0 - 1 - 2 - 3 - 4 - 0`. -/
private abbrev pentagon : HamiltonianCycleUndirectedInstance :=
  (5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)])

/-- The five-cycle is its own Hamiltonian cycle. -/
private theorem pentagon_isHamiltonian : (Graph pentagon).IsHamiltonian := by
  have a : ∀ u v : Fin 5, (u, v) ∈ [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)] →
      (Graph pentagon).Adj u v := by
    intro u v h
    rw [graph_adj]
    fin_cases u <;> fin_cases v <;> simp_all
  refine fun _ => ⟨0,
      (.cons (a 0 1 (by simp)) (.cons (a 1 2 (by simp)) (.cons (a 2 3 (by simp))
          (.cons (a 3 4 (by simp)) (.cons (a 4 0 (by simp)) .nil))))), ?_, ?_⟩
  · rw [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.isPath_def]
    simp
  · intro v
    fin_cases v <;> rfl

/-- No strict order orients the five-cycle: two consecutive edges must point away from or into
their common vertex, which alternates around an odd cycle. -/
private theorem pentagon_not_isComparability : ¬ IsComparabilityGraph (Graph pentagon) := by
  rintro ⟨r, hr, hadj⟩
  have adj : ∀ u v : Fin 5, (Graph pentagon).Adj u v ↔ u ≠ v ∧
      (((u : ℕ), (v : ℕ)) ∈ pentagon.2 ∨ ((v : ℕ), (u : ℕ)) ∈ pentagon.2) :=
    fun u v => graph_adj pentagon u v
  have e : ∀ u v : Fin 5, (Graph pentagon).Adj u v → r u v ∨ r v u := fun u v h => (hadj u v).1 h
  have n : ∀ u v : Fin 5, ¬ (Graph pentagon).Adj u v → ¬ r u v := fun u v h h' =>
    h ((hadj u v).2 (Or.inl h'))
  have tr : ∀ a b c : Fin 5, r a b → r b c → r a c := fun a b c => hr.trans a b c
  have as : ∀ a b : Fin 5, r a b → ¬ r b a := fun a b h h' => hr.irrefl a (tr a b a h h')
  have f₁ : ∀ a b c : Fin 5, (Graph pentagon).Adj b c → ¬ (Graph pentagon).Adj a c →
      r a b → r c b := fun a b c hbc hac hab =>
    (e b c hbc).resolve_left fun hbc' => n a c hac (tr a b c hab hbc')
  have f₂ : ∀ a b c : Fin 5, (Graph pentagon).Adj b c → ¬ (Graph pentagon).Adj c a →
      r b a → r b c := fun a b c hbc hca hba =>
    (e b c hbc).resolve_right fun hcb => n c a hca (tr c b a hcb hba)
  have y : ∀ u v : Fin 5, ((u : ℕ), (v : ℕ)) ∈ pentagon.2 → (Graph pentagon).Adj u v :=
    fun u v h => (adj u v).2 ⟨fun e => by subst e; revert h; revert u; decide, Or.inl h⟩
  have z : ∀ u v : Fin 5, ((u : ℕ), (v : ℕ)) ∉ pentagon.2 → ((v : ℕ), (u : ℕ)) ∉ pentagon.2 →
      ¬ (Graph pentagon).Adj u v := fun u v h h' a => by
    rcases ((adj u v).1 a).2 with a | a <;> contradiction
  rcases e 0 1 (y 0 1 (by decide)) with h | h
  · have h := f₁ 0 1 2 (y 1 2 (by decide)) (z 0 2 (by decide) (by decide)) h
    have h := f₂ 1 2 3 (y 2 3 (by decide)) (z 3 1 (by decide) (by decide)) h
    have h := f₁ 2 3 4 (y 3 4 (by decide)) (z 2 4 (by decide) (by decide)) h
    have h := f₂ 3 4 0 (y 4 0 (by decide)) (z 0 3 (by decide) (by decide)) h
    have h' := f₁ 4 0 1 (y 0 1 (by decide)) (z 4 1 (by decide) (by decide)) h
    exact as 0 1 ‹r 0 1› h'
  · have h := f₂ 0 1 2 (y 1 2 (by decide)) (z 2 0 (by decide) (by decide)) h
    have h := f₁ 1 2 3 (y 2 3 (by decide)) (z 1 3 (by decide) (by decide)) h
    have h := f₂ 2 3 4 (y 3 4 (by decide)) (z 4 2 (by decide) (by decide)) h
    have h := f₁ 3 4 0 (y 4 0 (by decide)) (z 3 0 (by decide) (by decide)) h
    have h' := f₂ 4 0 1 (y 0 1 (by decide)) (z 1 4 (by decide) (by decide)) h
    exact as 1 0 ‹r 1 0› h'

/-- The five-cycle is a well-formed HAMILTONIAN CIRCUIT instance and Hamiltonian, but it is not a
comparability graph: the decision problem rejects it. -/
example : HamiltonianCycleUndirected.WellFormed pentagon ∧
    HamiltonianCycleUndirectedFeasible pentagon ∧
        hamiltonianCircuitComparabilityDec (bitEncode pentagon) = false := by
  have hw : ¬ WellFormed pentagon := fun h => pentagon_not_isComparability h.2
  exact ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide,
    ⟨by decide, pentagon_isHamiltonian⟩, by simp [hamiltonianCircuitComparabilityDec,
        bitDecode_bitEncode, hw]⟩

/-- The instance needs at least one vertex. -/
example : ¬ WellFormed ((0, []) : HamiltonianCycleUndirectedInstance) := fun h =>
  absurd h.1.1 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : hamiltonianCircuitComparabilityDec [true] = false := by
  have h : bitDecode (α := HamiltonianCycleUndirectedInstance) [true] = none := rfl
  simp [hamiltonianCircuitComparabilityDec, h]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitComparability
