/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.CombinatorialAuctionDemand
import Mathlib.Data.List.MinMax

/-!
# Simulating demand by explicit bundle queries

A value query returns one number; a demand query returns a maximizing bundle. With a
complete table of values, attach each bundle to its net surplus and maximize the stored
scores. The transcript has one entry per bundle. No bit encoding, machine-time bound or
choice of tie-breaking rule is assumed.

Source: Blumrosen and Nisan, “Combinatorial Auctions”, *Algorithmic Game Theory* (2007),
§11.3.1 (configuration LP) and §§11.5.1–2 (queries and separation).
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction

/-- **Query transcript.** For each bundle, store the bundle and its surplus, using its value
`v S`. The order is the order of the chosen finite enumeration. -/
noncomputable def queryTable {M : Type*} [Fintype M] (v : Finset M → ℝ) (p : M → ℝ) :
    List (Finset M × ℝ) :=
  (Finset.univ : Finset (Finset M)).toList.map fun S => (S, v S - ∑ j ∈ S, p j)

/-- The exhaustive transcript contains exactly one row per bundle, including the empty one. -/
theorem queryTable_length {M : Type*} [Fintype M] (v : Finset M → ℝ) (p : M → ℝ) :
    (queryTable v p).length = 2 ^ Fintype.card M := by
  classical
  simp [queryTable, Fintype.card_finset]

/-- Every bundle is present with its own net surplus and no other reported value. -/
theorem mem_queryTable_iff {M : Type*} [Fintype M] (v : Finset M → ℝ) (p : M → ℝ)
    (S : Finset M) (r : ℝ) :
    (S, r) ∈ queryTable v p ↔ r = v S - ∑ j ∈ S, p j := by
  classical
  simp [queryTable, eq_comm]

/-- Maximizing the recorded scores returns a legal demand. The scorer `Prod.snd` consults
only the transcript, not the value oracle a second time. -/
theorem queryTable_argmax {M : Type*} [Fintype M] (v : Finset M → ℝ) (p : M → ℝ) :
    ∃ S ∈ demand v p,
      (queryTable v p).argmax Prod.snd = some (S, v S - ∑ j ∈ S, p j) := by
  classical
  cases h : (queryTable v p).argmax Prod.snd with
  | none =>
    have hz := List.argmax_eq_none.mp h
    have he := (mem_queryTable_iff v p ∅ _).2 rfl
    simp [hz] at he
  | some x =>
    rcases x with ⟨S, z⟩
    have hx := List.argmax_mem (Option.mem_def.mpr h)
    have hz := (mem_queryTable_iff v p S z).1 hx
    subst z
    refine ⟨S, ?_, rfl⟩
    intro T
    exact List.le_of_mem_argmax ((mem_queryTable_iff v p T _).2 rfl) (Option.mem_def.mpr h)

/-- **Separation by one demand answer per bidder.** At fixed nonnegative dual variables,
checking the reported maximizers suffices for *all* bundle inequalities. Any tied maximizer
works. If the check fails, that same bundle certifies a violated dual constraint.
Source: Blumrosen and Nisan (2007), §11.5.2, separation for the dual configuration LP. -/
theorem dualFeasible_iff_of_mem_demand {ι M : Type*} [Fintype ι] [Fintype M] [DecidableEq M]
    (v : ι → Finset M → ℝ) (u : ι → ℝ) (p : M → ℝ) (D : ι → Finset M)
    (hu : ∀ i, 0 ≤ u i) (hp : ∀ j, 0 ≤ p j) (hd : ∀ i, D i ∈ demand (v i) p) :
    (u, p) ∈ (configurationLP v).dualFeasible ↔ ∀ i, v i (D i) - (∑ j ∈ D i, p j) ≤ u i := by
  rw [mem_dualFeasible_iff]
  exact ⟨fun h i => h.2.2 i (D i), fun h => ⟨hu, hp, fun i S => (hd i S).trans (h i)⟩⟩

end MathlibExt.GameTheory.MechanismDesign.CombinatorialAuction
