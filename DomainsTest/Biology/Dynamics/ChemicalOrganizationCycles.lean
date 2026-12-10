/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ChemicalOrganizationCycles

/-!
# Tests for cycles in chemical organizations

A three-species network, with a two-cycle on `{a, b}` and a self-loop on `c`, exercises
both shapes of `IsCycle` and each part of
`cycles_necessary_and_organizations_ordered_by_cycles`: the new cycle is identified as the
self-loop, the organizations are ordered like their cycle sets in both directions, and the
larger organization contains a cycle.

Source: P. Kreyssig, G. Escuela, B. Reynaert, T. Veloz, B. Ibrahim, P. Dittrich, "Cycles
and the qualitative evolution of chemical systems", PLoS ONE (2012), Methods (closure,
self-maintenance, organizations, reactive sets) and Results (Definition 1, Lemma 1 with
proof, Corollary 1), https://doi.org/10.1371/journal.pone.0045772.
-/

namespace DomainsTest.Biology.ChemicalOrganizationCycles

open WantedExt.Biology.ChemicalOrganizationCyclesWanted
open MathlibExt.Biology.Dynamics.ComplexBalanced

/-- Three species: `a` and `b` form a two-cycle, `c` carries a self-loop. -/
inductive Sp | a | b | c deriving DecidableEq

/-- Three reactions: `a → b`, `b → a`, and the self-loop `c → c`. -/
inductive Rx | r0 | r1 | r2 deriving DecidableEq

private instance : Fintype Sp where
  elems := {.a, .b, .c}
  complete := by intro s; cases s <;> simp

private instance : Fintype Rx where
  elems := {.r0, .r1, .r2}
  complete := by intro r; cases r <;> simp

private def src : Rx → Sp → ℕ
  | .r0, .a => 1 | .r0, .b => 0 | .r0, .c => 0
  | .r1, .a => 0 | .r1, .b => 1 | .r1, .c => 0
  | .r2, .a => 0 | .r2, .b => 0 | .r2, .c => 1

private def prod : Rx → Sp → ℕ
  | .r0, .a => 0 | .r0, .b => 1 | .r0, .c => 0
  | .r1, .a => 1 | .r1, .b => 0 | .r1, .c => 0
  | .r2, .a => 0 | .r2, .b => 0 | .r2, .c => 1

private def net : ReactionNetwork Sp Rx := ⟨src, prod⟩

private def O1 : Finset Sp := {.a, .b}

private def O2 : Finset Sp := Finset.univ

private theorem hR1 : ReactionsOn net O1 = {.r0, .r1} := by decide

private theorem hR2 : ReactionsOn net O2 = {.r0, .r1, .r2} := by decide

private theorem hO1closed : IsClosed net O1 := by
  simp only [IsClosed, ReactionsOn, Support, Products]
  decide

private theorem hO1semi : IsSemiSelfMaintaining net O1 := by
  simp only [IsSemiSelfMaintaining, ReactionsOn, Support, Products]
  decide

private theorem hO1react : IsReactive net O1 := by
  simp only [IsReactive, ReactionsOn, Support, Products]
  decide

private theorem hO1self : IsSelfMaintaining net O1 := by
  refine ⟨fun _ => 1, fun r _ => one_pos, ?_⟩
  intro s hs
  simp only [O1, Finset.mem_insert, Finset.mem_singleton] at hs
  have hni : Rx.r0 ∉ ({Rx.r1} : Finset Rx) := by decide
  rw [hR1, Finset.sum_insert hni, Finset.sum_singleton]
  rcases hs with rfl | rfl
  · simp only [net, src, prod]
    norm_num
  · simp only [net, src, prod]
    norm_num

private theorem hO1org : IsOrganization net O1 := ⟨hO1closed, hO1self⟩

private theorem hO2closed : IsClosed net O2 := by
  simp only [IsClosed, ReactionsOn, Support, Products]
  decide

private theorem hO2semi : IsSemiSelfMaintaining net O2 := by
  simp only [IsSemiSelfMaintaining, ReactionsOn, Support, Products]
  decide

private theorem hO2react : IsReactive net O2 := by
  simp only [IsReactive, ReactionsOn, Support, Products]
  decide

private theorem hO2self : IsSelfMaintaining net O2 := by
  refine ⟨fun _ => 1, fun r _ => one_pos, ?_⟩
  intro s _
  have hni1 : Rx.r0 ∉ ({Rx.r1, Rx.r2} : Finset Rx) := by decide
  have hni2 : Rx.r1 ∉ ({Rx.r2} : Finset Rx) := by decide
  rw [hR2, Finset.sum_insert hni1, Finset.sum_insert hni2, Finset.sum_singleton]
  cases s <;> simp only [net, src, prod] <;> norm_num

private theorem hO2org : IsOrganization net O2 := ⟨hO2closed, hO2self⟩

private theorem hsub : O1 ⊂ O2 := by decide

private theorem hdiff : O2 \ O1 = {.c} := by decide

private theorem two_cycle : IsCycle net {.a, .b} :=
  ⟨1, ![Sp.a, Sp.b], by decide, by simp only [CausallyConnected]; decide⟩

private theorem self_loop : IsCycle net {.c} :=
  ⟨0, ![Sp.c], by decide, by simp only [CausallyConnected]; decide⟩

private theorem new_cycle_is_selfloop (C : Finset Sp) (hcyc : IsCycle net C)
    (hsubC : C ⊆ O2 \ O1) : C = {.c} := by
  rw [hdiff] at hsubC
  obtain ⟨n, f, hmem, -⟩ := hcyc
  have h0 : f 0 ∈ C := (hmem _).mpr ⟨0, rfl⟩
  have hf0 : f 0 = Sp.c := by simpa using hsubC h0
  apply le_antisymm hsubC
  intro s hs
  simp only [Finset.mem_singleton] at hs
  rw [hs, ← hf0]
  exact h0

private theorem part1_new_cycle : ∃ C, IsCycle net C ∧ C = {.c} := by
  obtain ⟨C, hcyc, hC⟩ := (cycles_necessary_and_organizations_ordered_by_cycles net).1 O1 O2 hO2react hO2semi hO1closed hsub
  exact ⟨C, hcyc, new_cycle_is_selfloop C hcyc hC⟩

private theorem part2_new_cycle_contains_c :
    ∃ C, IsCycle net C ∧ C ⊆ O2 ∧ Sp.c ∈ C := by
  obtain ⟨C, hcyc, hCO2, hnsub⟩ := (cycles_necessary_and_organizations_ordered_by_cycles net).2.1 O1 O2 hO1react hO1org hO2react hO2org hsub
  rw [Finset.not_subset] at hnsub
  obtain ⟨x, hxC, hxO1⟩ := hnsub
  have hxc : x = Sp.c := by
    cases x
    · exact absurd (by decide : Sp.a ∈ O1) hxO1
    · exact absurd (by decide : Sp.b ∈ O1) hxO1
    · rfl
  refine ⟨C, hcyc, hCO2, ?_⟩
  rw [← hxc]
  exact hxC

private theorem part3_forward : CyclesIn net O1 ⊆ CyclesIn net O2 :=
  ((cycles_necessary_and_organizations_ordered_by_cycles net).2.2.1 O1 O2 hO1react hO1org hO2react hO2org).mp (by decide)

private theorem part3_backward : ¬ CyclesIn net O2 ⊆ CyclesIn net O1 := by
  intro hsubC
  have h := ((cycles_necessary_and_organizations_ordered_by_cycles net).2.2.1 O2 O1 hO2react hO2org hO1react hO1org).mpr hsubC
  exact (by decide : Sp.c ∉ O1) (h (by decide : Sp.c ∈ O2))

private theorem part4_has_cycle : ∃ C, IsCycle net C ∧ C ⊆ O2 ∧ C.Nonempty := by
  obtain ⟨C, hcyc, hC⟩ := (cycles_necessary_and_organizations_ordered_by_cycles net).2.2.2 O2 hO2react hO2org ⟨O1, hO1closed, hsub⟩
  refine ⟨C, hcyc, hC, ?_⟩
  obtain ⟨n, f, hmem, -⟩ := hcyc
  exact ⟨f 0, (hmem _).mpr ⟨0, rfl⟩⟩

private theorem selfloop_distinguishes :
    {.c} ∈ CyclesIn net O2 ∧ {.c} ∉ CyclesIn net O1 := by
  constructor
  · exact ⟨self_loop, by decide⟩
  · intro h
    exact (by decide : ¬ ({.c} : Finset Sp) ⊆ O1) h.2

end DomainsTest.Biology.ChemicalOrganizationCycles
