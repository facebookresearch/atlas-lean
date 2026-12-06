/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsMakespanDefs

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsMakespan

open MetaMathlibExt.Complexity.NPComplete.F3UnitChainsLateJobs (ChainsWellFormed)
open MetaMathlibExt.Complexity.NPComplete.UnitDedicatedProcessorMakespan
  (UnitDedicatedProcessorInstance)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : TwoProcessorUnitDedicatedChainsInstance) :
    twoProcessorUnitDedicatedChainsMakespanDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoProcessorUnitDedicatedChainsMakespanFeasible i := by
  simp [twoProcessorUnitDedicatedChainsMakespanDec, bitDecode_bitEncode]

/-- Arcs that increase the job index form no cycle. -/
private theorem acyclic_of_lt (l : List (ℕ × ℕ)) (h : ∀ a ∈ l, a.1 < a.2) (i : ℕ) :
    ¬ Relation.TransGen (fun i j => (i, j) ∈ l) i i := by
  have key : ∀ a b, Relation.TransGen (fun i j => (i, j) ∈ l) a b → a < b := by
    intro a b hab
    induction hab with
    | single hab => exact h _ hab
    | tail _ hbc ih => exact ih.trans (h _ hbc)
  exact fun hi => lt_irrefl i (key i i hi)

/-- Two unit tasks on processors `f₀` and `f₁` of two, arcs `arcs`, makespan bound `K`. -/
private abbrev two (f₀ f₁ : List ℕ) (arcs : List (ℕ × ℕ)) (K : ℕ) :
    TwoProcessorUnitDedicatedChainsInstance :=
  ((2, [f₀, f₁], K), arcs)

private theorem chain_wellFormed (K : ℕ) (hK : 0 < K) : WellFormed (two [0] [1] [(0, 1)] K) :=
  ⟨⟨Nat.two_pos, by simp, hK⟩, rfl, by simp, by simp, by simp, by simp,
    acyclic_of_lt _ (by simp)⟩

/-- Task `1` follows task `0` and completes at `2`. -/
private theorem chain_two : TwoProcessorUnitDedicatedChainsMakespanFeasible
    (two [0] [1] [(0, 1)] 2) :=
  ⟨fun j => j.1, by unfold IsSchedule; decide, by decide⟩

/-- The arc forces task `1` to start at `1` or later, past the bound `1`. -/
private theorem chain_one : ¬ TwoProcessorUnitDedicatedChainsMakespanFeasible
    (two [0] [1] [(0, 1)] 1) := by
  rintro ⟨s, ⟨-, harc⟩, hK⟩
  have a := harc ⟨0, by decide⟩ ⟨1, by decide⟩ (by simp)
  have e := hK ⟨1, by decide⟩
  change s _ + 1 ≤ 1 at e
  omega

/-- Without the arc, tasks on different processors run at once; on a shared processor they
cannot. -/
example : TwoProcessorUnitDedicatedChainsMakespanFeasible (two [0] [1] [] 1) ∧
    ¬ TwoProcessorUnitDedicatedChainsMakespanFeasible (two [0] [0] [] 1) := by
  refine ⟨⟨fun _ => 0, by unfold IsSchedule; decide, by decide⟩, ?_⟩
  rintro ⟨s, ⟨hd, -⟩, hK⟩
  have d := hd ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) ⟨0, by simp, by simp⟩
  have e0 := hK ⟨0, by decide⟩
  have e1 := hK ⟨1, by decide⟩
  change s _ + 1 ≤ 1 at e0 e1
  omega

/-- The decision problem accepts the encoding of the chain with bound `2`. -/
example : twoProcessorUnitDedicatedChainsMakespanDec (bitEncode (two [0] [1] [(0, 1)] 2)) =
    true := by
  simp [twoProcessorUnitDedicatedChainsMakespanDec, bitDecode_bitEncode,
    chain_wellFormed 2 (by decide), chain_two]

/-- It rejects the encoding of the well-formed chain with bound `1`. -/
example : WellFormed (two [0] [1] [(0, 1)] 1) ∧
    twoProcessorUnitDedicatedChainsMakespanDec (bitEncode (two [0] [1] [(0, 1)] 1)) = false :=
  ⟨chain_wellFormed 1 (by decide), by
    simp [twoProcessorUnitDedicatedChainsMakespanDec, bitDecode_bitEncode, chain_one]⟩

/-- Malformed: processor `2` of two, though both tasks run at once. -/
example : TwoProcessorUnitDedicatedChainsMakespanFeasible (two [0] [2] [] 1) ∧
    ¬ WellFormed (two [0] [2] [] 1) :=
  ⟨⟨fun _ => 0, by unfold IsSchedule; decide, by decide⟩,
    fun h => absurd ((h.1.2.1 [2] (by simp)).2.2 2 (by simp)) (by decide)⟩

/-- Malformed: an empty processor set, or task `0` with two successors. -/
example : ¬ WellFormed (two [] [1] [] 1) ∧
    ¬ WellFormed (((2, [[0], [1], [0]], 3), [(0, 1), (0, 2)]) :
      TwoProcessorUnitDedicatedChainsInstance) :=
  ⟨fun h => absurd (h.1.2.1 [] (by simp)).1 (by decide),
    fun h => absurd (h.2.2.2.2.1 (0, 1) (by simp) (0, 2) (by simp) rfl) (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoProcessorUnitDedicatedChainsMakespanDec [true] = false := by
  have h : bitDecode (α := TwoProcessorUnitDedicatedChainsInstance) [true] = none := rfl
  simp [twoProcessorUnitDedicatedChainsMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsMakespan
