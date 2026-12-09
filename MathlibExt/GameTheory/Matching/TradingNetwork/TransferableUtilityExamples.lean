/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.TradingNetwork.TransferableUtility
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Examples of trading networks with transferable utility

Two trading networks of Hatfield et al. In the first, one agent can sell two trades to another,
each nonempty set of them costing the seller `4` and worth `3` to the buyer: the empty outcome is
stable, but there is no competitive equilibrium
(`twoTrades_isStable_empty_and_not_exists_isCompetitiveEquilibrium`). In the second, an agent needs
two complementary inputs from two sellers, each of which can sell only one unit and has another
buyer: no outcome is stable, so there is no competitive equilibrium
(`complementaryInputs_not_exists_isStable`).

## Main results

* `twoTrades_isStable_empty_and_not_exists_isCompetitiveEquilibrium`: a stable outcome need not be
  supported by competitive equilibrium prices.
* `complementaryInputs_not_exists_isStable`: complementary inputs can rule out stable outcomes.

## Implementation notes

* Agents and trades are numbered from `0`. In `twoTrades`, agents `0` and `1` are `i` and `j`, and
  trades `0` and `1` are `χ` and `ψ`; in `complementaryInputs`, agents `0`–`3` are `i`, `j`, `k`
  and `l`, and trades `0`–`3` are `ψ`, `ψ̂`, `ω` and `ω̂`.
* In `twoTrades`, the trades of a competitive equilibrium are efficient, so they are `∅`, which no
  prices support.
* In `complementaryInputs`, a stable outcome is the outcome of its trades at some prices. The seven
  sets of trades in which a seller sells both of its trades are not individually rational. Each of
  the other nine has a block, by cases: `i`'s inputs at `7/8` and `1/16`, or at `1/16` and `7/8`;
  its missing input at `7/8`; or, when `i` buys both inputs, `j`'s purchase at `5/8` from the
  seller paid at most `1/2`.

Public helpers: `twoTrades` and `complementaryInputs`.

## References

* J. W. Hatfield, S. D. Kominers, A. Nichifor, M. Ostrovsky and A. Westkamp, *Stability and
  Competitive Equilibrium in Trading Networks*, Journal of Political Economy 121(5) (2013),
  966–1005, Sections III.B and III.C.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.TradingNetwork

namespace TUTradingNetwork

open Finset

variable {I Ω : Type*} [DecidableEq I] [DecidableEq Ω] {N : TUTradingNetwork I Ω}

-- Individual rationality: each agent prefers its contracts of `A` to any subset of them.
private theorem utility_le_of_isIndividuallyRational {A W : Finset (Ω × ℝ)}
    (hA : IsFeasible (↑A : Set (Ω × ℝ))) (hIR : N.IsIndividuallyRational A) {i : I}
    (hW : W ⊆ N.contractsOf i A) : N.utility i W ≤ N.utility i A := by
  rw [← utility_contractsOf i A]
  refine (hIR i).2 W ⟨⟨fun z hz => ?_, fun z hz => (mem_contractsOf.1 (hW hz)).2⟩, ?_⟩
  · exact mem_coe.2 (mem_contractsOf.1 (hW (mem_coe.1 hz))).1
  · exact hA.mono fun z hz => (mem_contractsOf.1 (hW (mem_coe.1 hz))).1

-- To block `A` with `Z`, it suffices that every agent of `Z` strictly prefers a candidate
-- containing its contracts of `Z` to every candidate that does not.
private theorem isBlock_of {A Z : Finset (Ω × ℝ)} (hne : Z.Nonempty)
    (hZ : IsFeasible (↑Z : Set (Ω × ℝ)))
    (hdis : Disjoint Z A)
    (h : ∀ i ∈ N.agents Z, ∃ Y : Finset (Ω × ℝ), N.IsCandidate i ↑(Z ∪ A) Y ∧
      N.contractsOf i Z ⊆ Y ∧
      ∀ W ⊆ N.contractsOf i (Z ∪ A), ¬ N.contractsOf i Z ⊆ W → N.utility i W < N.utility i Y) :
    N.IsBlock A Z := by
  refine ⟨hne, hZ, hdis, fun i hi Y hY => ?_⟩
  obtain ⟨Y', hY', hsub, hlt⟩ := h i hi
  by_contra hnot
  have hWsub : Y ⊆ N.contractsOf i (Z ∪ A) := fun y hy =>
    mem_contractsOf.2 ⟨mem_coe.1 (hY.1.1.1 (mem_coe.2 hy)), hY.1.1.2 y hy⟩
  exact (not_le.2 (hlt Y hWsub hnot)) (hY.2 Y' hY')

-- To block `A` with `Z`, it suffices that every agent `i` of `Z` strictly prefers a feasible `Y`,
-- among its contracts `T` of `Z ∪ A`, containing its contracts of `Z`, to every subset of `T` that
-- does not contain them.
private theorem isBlock_of_forall_subset {A Z : Finset (Ω × ℝ)} (hne : Z.Nonempty)
    (hZ : IsFeasible (↑Z : Set (Ω × ℝ))) (hdis : Disjoint Z A)
    (h : ∀ i ∈ N.agents Z, ∃ T Y : Finset (Ω × ℝ), N.contractsOf i (Z ∪ A) = T ∧ Y ⊆ T ∧
      IsFeasible (↑Y : Set (Ω × ℝ)) ∧ N.contractsOf i Z ⊆ Y ∧
      ∀ W ⊆ T, ¬ N.contractsOf i Z ⊆ W → N.utility i W < N.utility i Y) :
    N.IsBlock A Z := by
  refine isBlock_of hne hZ hdis fun i hi => ?_
  obtain ⟨T, Y, hT, hYT, hY, hZY, hlt⟩ := h i hi
  subst hT
  refine ⟨Y, ⟨⟨fun y hy => mem_coe.2 (mem_contractsOf.1 (hYT (mem_coe.1 hy))).1,
    fun y hy => (mem_contractsOf.1 (hYT hy)).2⟩, hY⟩, hZY, hlt⟩

-- The subsets of a set of two elements.
private theorem subset_pair {α : Type*} [DecidableEq α] {a b : α} {W : Finset α} (h : W ⊆ {a, b}) :
    W = ∅ ∨ W = {a} ∨ W = {b} ∨ W = {a, b} := by
  by_cases ha : a ∈ W <;> by_cases hb : b ∈ W
  · refine Or.inr (Or.inr (Or.inr (subset_antisymm h ?_)))
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact ha
    · exact (mem_singleton.1 hx) ▸ hb
  · refine Or.inr (Or.inl (subset_antisymm (fun x hx => ?_) (singleton_subset_iff.2 ha)))
    rcases mem_insert.1 (h hx) with rfl | hx'
    · exact mem_singleton_self _
    · exact absurd ((mem_singleton.1 hx') ▸ hx) hb
  · refine Or.inr (Or.inr (Or.inl (subset_antisymm (fun x hx => ?_) (singleton_subset_iff.2 hb))))
    rcases mem_insert.1 (h hx) with rfl | hx'
    · exact absurd hx ha
    · exact hx'
  · refine Or.inl (eq_empty_of_forall_notMem fun x hx => ?_)
    rcases mem_insert.1 (h hx) with rfl | hx'
    · exact ha hx
    · exact hb ((mem_singleton.1 hx') ▸ hx)

omit [DecidableEq I] [DecidableEq Ω] in
private theorem isFeasible_singleton (c : Ω × ℝ) :
    IsFeasible (↑({c} : Finset (Ω × ℝ)) : Set (Ω × ℝ)) := by
  simp [IsFeasible]

omit [DecidableEq I] in
private theorem isFeasible_pair {c d : Ω × ℝ} (h : c.1 ≠ d.1) :
    IsFeasible (↑({c, d} : Finset (Ω × ℝ)) : Set (Ω × ℝ)) := by
  intro x hx y hy hxy
  simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rfl
  · exact absurd hxy h
  · exact absurd hxy.symm h
  · rfl

omit [DecidableEq I] in
private theorem disjoint_outcomeOf {Z : Finset (Ω × ℝ)} {Ψ : Finset Ω} {q : Ω → ℝ}
    (h : ∀ z ∈ Z, z.1 ∉ Ψ) : Disjoint Z (outcomeOf Ψ q) :=
  disjoint_left.2 fun z hz hz' => h z hz (mem_outcomeOf.1 hz').1

omit [DecidableEq I] [DecidableEq Ω] in
private theorem forall_subset_pair_of {α : Type*} [DecidableEq α] {a b : α} {P : Finset α → Prop}
    (h0 : P ∅) (h1 : P {a}) (h2 : P {b}) (h3 : P {a, b}) : ∀ W ⊆ ({a, b} : Finset α), P W :=
  fun W hW => by rcases subset_pair hW with rfl | rfl | rfl | rfl <;> assumption

omit [DecidableEq I] [DecidableEq Ω] in
private theorem forall_subset_singleton_of {α : Type*} {a : α} {P : Finset α → Prop}
    (h0 : P ∅) (h1 : P {a}) : ∀ W ⊆ ({a} : Finset α), P W :=
  fun W hW => by rcases subset_singleton_iff.1 hW with rfl | rfl <;> assumption

namespace Examples

/-! ### Two trades between the same agents -/

-- The network of agents `0` and `1` with two trades `0` and `1`, both sold by `0` to `1`;
-- every nonempty set of trades is worth `-4` to `0` and `3` to `1`.
noncomputable def twoTrades : TUTradingNetwork (Fin 2) (Fin 2) where
  seller _ := 0
  buyer _ := 1
  seller_ne_buyer _ := by decide
  val i Ψ := if Ψ = ∅ then ((0 : ℝ) : WithBot ℝ) else if i = 0 then ((-4 : ℝ) : WithBot ℝ)
    else ((3 : ℝ) : WithBot ℝ)
  val_eq i Ψ := by
    rw [filter_true_of_mem fun ω _ => by fin_cases i <;> simp]
  val_empty_ne_bot i := by simp

private theorem twoTrades_utility_zero {Z : Finset (Fin 2 × ℝ)} (hZ : Z.Nonempty) :
    twoTrades.utility 0 Z = (((-4 : ℝ) + ∑ z ∈ Z, z.2 : ℝ) : WithBot ℝ) := by
  simp [utility, twoTrades, transfer, hZ.ne_empty]

private theorem twoTrades_utility_one {Z : Finset (Fin 2 × ℝ)} (hZ : Z.Nonempty) :
    twoTrades.utility 1 Z = (((3 : ℝ) - ∑ z ∈ Z, z.2 : ℝ) : WithBot ℝ) := by
  simp [utility, twoTrades, transfer, hZ.ne_empty]
  norm_cast

private theorem twoTrades_utility_empty (i : Fin 2) :
    twoTrades.utility i ∅ = ((0 : ℝ) : WithBot ℝ) := by
  simp [utility, twoTrades, transfer]

/-- **A stable outcome need not be supported by competitive equilibrium prices.** In the trading
network with two agents `i` and `j` and two trades `χ` and `ψ`, both sold by `i` to `j`, where
`uᵢ(Ψ) = -4` and `uⱼ(Ψ) = 3` for every nonempty `Ψ` and `uᵢ(∅) = uⱼ(∅) = 0` (`twoTrades`), the
empty outcome is stable, but there is no competitive equilibrium, so no price vector supports it.

Source's version: Hatfield et al. restrict the competitive equilibria to the form `[∅; p]` with
their Theorem 3, which assumes full substitutability; their Theorem 2 suffices, as `∅` is the only
efficient set of trades.

Source: J. W. Hatfield, S. D. Kominers, A. Nichifor, M. Ostrovsky and A. Westkamp, *Stability and
Competitive Equilibrium in Trading Networks*, Journal of Political Economy 121(5) (2013), 966–1005,
Section III.B, Example 1, p. 982 (the published version, read). -/
theorem twoTrades_isStable_empty_and_not_exists_isCompetitiveEquilibrium :
    twoTrades.IsStable ∅ ∧ ¬ ∃ Ψ p, twoTrades.IsCompetitiveEquilibrium Ψ p := by
  refine ⟨⟨by simp [IsFeasible], fun i => ⟨⟨⟨by simp [contractsOf], by simp [contractsOf]⟩,
    by simp [contractsOf, IsFeasible]⟩,
    fun W hW => ?_⟩, fun Z hZ => ?_⟩, ?_⟩
  · -- the empty outcome is individually rational: nothing else is a candidate
    have : W = ∅ := by simpa using hW.1.1
    subst this
    exact le_rfl
  · -- a block would make both agents gain, and the total value of a nonempty set is `-1`
    have hinv : ∀ (i : Fin 2) (z : Fin 2 × ℝ), twoTrades.Involves i z.1 := fun i z => by
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hgain : ∀ i : Fin 2, twoTrades.utility i ∅ < twoTrades.utility i Z := fun i => by
      obtain ⟨z, hz⟩ := hZ.1
      have hi : i ∈ twoTrades.agents Z := mem_agents.2 ⟨z, hz, hinv i z⟩
      obtain ⟨Y, hY⟩ := twoTrades.exists_mem_choice i (Z ∪ ∅)
      obtain ⟨hZY, hlt⟩ := utility_lt_of_isBlock (by simp [IsFeasible]) hZ hi hY
      have hYZ : Y = Z := by
        refine subset_antisymm (fun y hy => ?_) (fun z hz => hZY (mem_contractsOf.2 ⟨hz, hinv i z⟩))
        simpa using hY.1.1.1 (mem_coe.2 hy)
      rwa [hYZ] at hlt
    have h0 := hgain 0
    have h1 := hgain 1
    rw [twoTrades_utility_empty, twoTrades_utility_zero hZ.1] at h0
    rw [twoTrades_utility_empty, twoTrades_utility_one hZ.1] at h1
    rw [WithBot.coe_lt_coe] at h0 h1
    linarith
  · -- a competitive equilibrium would trade the only efficient set, `∅`, at prices `p` with
    -- `p₀ ≥ 3`, `p₁ ≥ 3` and `p₀ + p₁ ≤ 4`
    rintro ⟨Ψ, p, h⟩
    have heff := (isEfficient_and_isStable_of_isCompetitiveEquilibrium h).1 ∅
    have hΨ : Ψ = ∅ := by
      by_contra hne
      have hv : ∑ i, twoTrades.val i Ψ = (((-4 : ℝ) + 3 : ℝ) : WithBot ℝ) := by
        rw [Fin.sum_univ_two, WithBot.coe_add]
        simp [twoTrades, hne]
      have hv0 : ∑ i, twoTrades.val i ∅ = ((0 : ℝ) : WithBot ℝ) := by simp [twoTrades]
      rw [hv, hv0, WithBot.coe_le_coe] at heff
      norm_num at heff
    subst hΨ
    have hdem : ∀ i, (∅ : Finset (Fin 2)) ∈ twoTrades.demand i p := fun i => by
      simpa using h i
    have hall : ∀ i, twoTrades.tradesOf i = univ := fun i => by
      ext ω
      simp only [tradesOf, mem_filter, mem_univ, true_and, iff_true]
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hsum : ∀ Φ : Finset (Fin 2), ∑ z ∈ outcomeOf Φ p, z.2 = ∑ ω ∈ Φ, p ω := fun Φ => by
      rw [outcomeOf, sum_image fun a _ b _ h => (Prod.ext_iff.1 h).1]
    have hne : ∀ Φ : Finset (Fin 2), Φ.Nonempty → (outcomeOf Φ p).Nonempty := fun Φ hΦ =>
      hΦ.image _
    have hempty : outcomeOf (∅ : Finset (Fin 2)) p = ∅ := by simp [outcomeOf]
    have h10 := (hdem 1).2 {0} (by simp [hall])
    have h11 := (hdem 1).2 {1} (by simp [hall])
    have h0 := (hdem 0).2 univ (by simp [hall])
    rw [twoTrades_utility_one (hne _ (singleton_nonempty _)), hsum, hempty,
      twoTrades_utility_empty, WithBot.coe_le_coe, sum_singleton] at h10 h11
    rw [twoTrades_utility_zero (hne _ univ_nonempty), hsum, hempty, twoTrades_utility_empty,
      WithBot.coe_le_coe, Fin.sum_univ_two] at h0
    linarith

/-! ### Complementary inputs -/

-- The network of agents `0`, `1`, `2`, `3` (`i`, `j`, `k`, `l`) with trades `0` and `1` sold by `2`
-- to `0` and to `1` (`ψ`, `ψ̂`) and trades `2` and `3` sold by `3` to `0` and to `1` (`ω`, `ω̂`):
-- agent `0` values its two inputs together at `1`, agent `1` values one or both of its inputs at
-- `3/4`, and the sellers `2` and `3` can each sell only one unit.
noncomputable def complementaryInputs : TUTradingNetwork (Fin 4) (Fin 4) where
  seller := ![2, 2, 3, 3]
  buyer := ![0, 1, 0, 1]
  seller_ne_buyer ω := by fin_cases ω <;> decide
  val a Ψ :=
    if a = 0 then (if 0 ∈ Ψ ∧ 2 ∈ Ψ then ((1 : ℝ) : WithBot ℝ) else ((0 : ℝ) : WithBot ℝ))
    else if a = 1 then
      (if 1 ∈ Ψ ∨ 3 ∈ Ψ then ((3 / 4 : ℝ) : WithBot ℝ) else ((0 : ℝ) : WithBot ℝ))
    else if a = 2 then (if 0 ∈ Ψ ∧ 1 ∈ Ψ then ⊥ else ((0 : ℝ) : WithBot ℝ))
    else (if 2 ∈ Ψ ∧ 3 ∈ Ψ then ⊥ else ((0 : ℝ) : WithBot ℝ))
  val_eq a Ψ := by fin_cases a <;> simp [mem_filter]
  val_empty_ne_bot a := by fin_cases a <;> simp

-- An outcome in which a seller sells both of its trades is not individually rational.
private theorem complementaryInputs_not_isStable_of_both {Ψ : Finset (Fin 4)} (q : Fin 4 → ℝ)
    (h : (0 ∈ Ψ ∧ 1 ∈ Ψ) ∨ (2 ∈ Ψ ∧ 3 ∈ Ψ)) :
    ¬ complementaryInputs.IsStable (outcomeOf Ψ q) := by
  intro hst
  have key : ∀ a : Fin 4, complementaryInputs.val a Ψ = ⊥ →
      False := fun a ha => by
    have := utility_le_of_isIndividuallyRational hst.1 hst.2.1 (i := a) (empty_subset _)
    rw [utility_outcomeOf, ha, WithBot.bot_add] at this
    have h0 : complementaryInputs.utility a ∅ = complementaryInputs.val a ∅ := by
      simp [utility, transfer]
    rw [h0, le_bot_iff] at this
    exact complementaryInputs.val_empty_ne_bot a this
  rcases h with h | h
  · exact key 2 (by simp [complementaryInputs, h.1, h.2])
  · exact key 3 (by simp [complementaryInputs, h.1, h.2])

section ComplementaryInputsCases

attribute [local simp] utility transfer contractsOf Involves outcomeOf agents filter_insert
  filter_singleton complementaryInputs

-- Computes the utilities in a hypothesis `h` as real numbers.
local macro "simp_utility_at " h:ident : tactic =>
  `(tactic| (simp at $h:ident; try norm_cast at $h:ident))

-- Lists the agents of an explicit set of contracts in a hypothesis `h`.
local macro "simp_agents_at " h:ident : tactic => `(tactic| simp at $h:ident)

-- Proves an equality of explicit sets of contracts by cases on the trade.
local macro "ext_contracts" : tactic =>
  `(tactic| (ext ⟨ω, x⟩; fin_cases ω <;> simp))

-- Proves an inclusion of explicit sets of contracts by cases on the trade.
local macro "subset_contracts" : tactic =>
  `(tactic| (intro ⟨ω, x⟩ hz; fin_cases ω <;> simp at hz ⊢ <;> simp [hz]))

-- Introduces `¬ Z_i ⊆ W` and compares the computed utilities, with the facts in the context.
local macro "compare_utilities" : tactic =>
  `(tactic| (intro hnot; simp at hnot ⊢ <;> (try norm_cast) <;> (try norm_num) <;> linarith))

-- Nothing is traded: agent `0` buys both inputs from `2` and `3` at `7/8` and `1/16`.
private theorem complementaryInputs_not_isStable_empty (q : Fin 4 → ℝ) :
    ¬ complementaryInputs.IsStable (outcomeOf (∅ : Finset (Fin 4)) q) := by
  intro hst
  refine hst.2.2 {((0 : Fin 4), (7 / 8 : ℝ)), ((2 : Fin 4), (1 / 16 : ℝ))}
    (isBlock_of_forall_subset (by simp) (isFeasible_pair (by simp))
      (disjoint_outcomeOf (by simp)) ?_)
  intro a ha
  simp_agents_at ha
  rcases ha with rfl | rfl | rfl
  · refine ⟨{((2 : Fin 4), (1 / 16 : ℝ))},
      {((2 : Fin 4), (1 / 16 : ℝ))},
      ?_, by simp, isFeasible_singleton _, ?_, ?_⟩
    · ext_contracts
    · subset_contracts
    · refine forall_subset_singleton_of ?_ ?_ <;> compare_utilities
  · refine ⟨{((0 : Fin 4), (7 / 8 : ℝ))},
      {((0 : Fin 4), (7 / 8 : ℝ))},
      ?_, by simp, isFeasible_singleton _, ?_, ?_⟩
    · ext_contracts
    · subset_contracts
    · refine forall_subset_singleton_of ?_ ?_ <;> compare_utilities
  · refine ⟨{((0 : Fin 4), (7 / 8 : ℝ)), ((2 : Fin 4), (1 / 16 : ℝ))},
      {((0 : Fin 4), (7 / 8 : ℝ)), ((2 : Fin 4), (1 / 16 : ℝ))},
      ?_, by simp, isFeasible_pair (by simp), ?_, ?_⟩
    · ext_contracts
    · subset_contracts
    · refine forall_subset_pair_of ?_ ?_ ?_ ?_ <;> compare_utilities

-- Only `ψ̂` is traded: agent `0` buys both inputs from `2` and `3` at `7/8` and `1/16`.
private theorem complementaryInputs_not_isStable_one (q : Fin 4 → ℝ) :
    ¬ complementaryInputs.IsStable (outcomeOf ({1} : Finset (Fin 4)) q) := by
  intro hst
  have hir0 := utility_le_of_isIndividuallyRational hst.1 hst.2.1 (i := 1)
    (W := ∅) (by simp)
  simp_utility_at hir0
  refine hst.2.2 {((0 : Fin 4), (7 / 8 : ℝ)), ((2 : Fin 4), (1 / 16 : ℝ))}
    (isBlock_of_forall_subset (by simp) (isFeasible_pair (by simp))
      (disjoint_outcomeOf (by simp)) ?_)
  intro a ha
  simp_agents_at ha
  rcases ha with rfl | rfl | rfl
  · refine ⟨{((2 : Fin 4), (1 / 16 : ℝ))},
      {((2 : Fin 4), (1 / 16 : ℝ))},
      ?_, by simp, isFeasible_singleton _, ?_, ?_⟩
    · ext_contracts
    · subset_contracts
    · refine forall_subset_singleton_of ?_ ?_ <;> compare_utilities
  · refine ⟨{((0 : Fin 4), (7 / 8 : ℝ)), ((1 : Fin 4), q 1)},
      {((0 : Fin 4), (7 / 8 : ℝ))},
      ?_, by simp, isFeasible_singleton _, ?_, ?_⟩
    · ext_contracts
    · subset_contracts
    · refine forall_subset_pair_of ?_ ?_ ?_ ?_ <;> compare_utilities
  · refine ⟨{((0 : Fin 4), (7 / 8 : ℝ)), ((2 : Fin 4), (1 / 16 : ℝ))},
      {((0 : Fin 4), (7 / 8 : ℝ)), ((2 : Fin 4), (1 / 16 : ℝ))},
      ?_, by simp, isFeasible_pair (by simp), ?_, ?_⟩
    · ext_contracts
    · subset_contracts
    · refine forall_subset_pair_of ?_ ?_ ?_ ?_ <;> compare_utilities

-- Only `ω̂` is traded: agent `0` buys both inputs from `2` and `3` at `1/16` and `7/8`.
private theorem complementaryInputs_not_isStable_three (q : Fin 4 → ℝ) :
    ¬ complementaryInputs.IsStable (outcomeOf ({3} : Finset (Fin 4)) q) := by
  intro hst
  have hir0 := utility_le_of_isIndividuallyRational hst.1 hst.2.1 (i := 1)
    (W := ∅) (by simp)
  simp_utility_at hir0
  refine hst.2.2 {((0 : Fin 4), (1 / 16 : ℝ)), ((2 : Fin 4), (7 / 8 : ℝ))}
    (isBlock_of_forall_subset (by simp) (isFeasible_pair (by simp))
      (disjoint_outcomeOf (by simp)) ?_)
  intro a ha
  simp_agents_at ha
  rcases ha with rfl | rfl | rfl
  · refine ⟨{((2 : Fin 4), (7 / 8 : ℝ)), ((3 : Fin 4), q 3)},
      {((2 : Fin 4), (7 / 8 : ℝ))},
      ?_, by simp, isFeasible_singleton _, ?_, ?_⟩
    · ext_contracts
    · subset_contracts
    · refine forall_subset_pair_of ?_ ?_ ?_ ?_ <;> compare_utilities
  · refine ⟨{((0 : Fin 4), (1 / 16 : ℝ))},
      {((0 : Fin 4), (1 / 16 : ℝ))},
      ?_, by simp, isFeasible_singleton _, ?_, ?_⟩
    · ext_contracts
    · subset_contracts
    · refine forall_subset_singleton_of ?_ ?_ <;> compare_utilities
  · refine ⟨{((0 : Fin 4), (1 / 16 : ℝ)), ((2 : Fin 4), (7 / 8 : ℝ))},
      {((0 : Fin 4), (1 / 16 : ℝ)), ((2 : Fin 4), (7 / 8 : ℝ))},
      ?_, by simp, isFeasible_pair (by simp), ?_, ?_⟩
    · ext_contracts
    · subset_contracts
    · refine forall_subset_pair_of ?_ ?_ ?_ ?_ <;> compare_utilities

-- Both `ψ̂` and `ω̂` are traded, so at prices `0`: agent `0` buys both inputs at `7/8` and `1/16`.
private theorem complementaryInputs_not_isStable_one_three (q : Fin 4 → ℝ) :
    ¬ complementaryInputs.IsStable (outcomeOf ({1, 3} : Finset (Fin 4)) q) := by
  intro hst
  have hir0 := utility_le_of_isIndividuallyRational hst.1 hst.2.1 (i := 1)
    (W := {((1 : Fin 4), q 1)}) (by simp)
  simp_utility_at hir0
  have hir1 := utility_le_of_isIndividuallyRational hst.1 hst.2.1 (i := 1)
    (W := {((3 : Fin 4), q 3)}) (by simp)
  simp_utility_at hir1
  refine hst.2.2 {((0 : Fin 4), (7 / 8 : ℝ)), ((2 : Fin 4), (1 / 16 : ℝ))}
    (isBlock_of_forall_subset (by simp) (isFeasible_pair (by simp))
      (disjoint_outcomeOf (by simp)) ?_)
  intro a ha
  simp_agents_at ha
  rcases ha with rfl | rfl | rfl
  · refine ⟨{((2 : Fin 4), (1 / 16 : ℝ)), ((3 : Fin 4), q 3)},
      {((2 : Fin 4), (1 / 16 : ℝ))},
      ?_, by simp, isFeasible_singleton _, ?_, ?_⟩
    · ext_contracts
    · subset_contracts
    · refine forall_subset_pair_of ?_ ?_ ?_ ?_ <;> compare_utilities
  · refine ⟨{((0 : Fin 4), (7 / 8 : ℝ)), ((1 : Fin 4), q 1)},
      {((0 : Fin 4), (7 / 8 : ℝ))},
      ?_, by simp, isFeasible_singleton _, ?_, ?_⟩
    · ext_contracts
    · subset_contracts
    · refine forall_subset_pair_of ?_ ?_ ?_ ?_ <;> compare_utilities
  · refine ⟨{((0 : Fin 4), (7 / 8 : ℝ)), ((2 : Fin 4), (1 / 16 : ℝ))},
      {((0 : Fin 4), (7 / 8 : ℝ)), ((2 : Fin 4), (1 / 16 : ℝ))},
      ?_, by simp, isFeasible_pair (by simp), ?_, ?_⟩
    · ext_contracts
    · subset_contracts
    · refine forall_subset_pair_of ?_ ?_ ?_ ?_ <;> compare_utilities

-- Agent `0` buys `ψ` alone, so at a price of at most `0`: it buys `ω` from `3` at `7/8`.
private theorem complementaryInputs_not_isStable_zero (q : Fin 4 → ℝ) :
    ¬ complementaryInputs.IsStable (outcomeOf ({0} : Finset (Fin 4)) q) := by
  intro hst
  have hir0 := utility_le_of_isIndividuallyRational hst.1 hst.2.1 (i := 0)
    (W := ∅) (by simp)
  simp_utility_at hir0
  refine hst.2.2 {((2 : Fin 4), (7 / 8 : ℝ))}
    (isBlock_of_forall_subset (by simp) (isFeasible_singleton _) (disjoint_outcomeOf (by simp)) ?_)
  intro a ha
  simp_agents_at ha
  rcases ha with rfl | rfl
  · refine ⟨{((2 : Fin 4), (7 / 8 : ℝ))},
      {((2 : Fin 4), (7 / 8 : ℝ))},
      ?_, by simp, isFeasible_singleton _, ?_, ?_⟩
    · ext_contracts
    · subset_contracts
    · refine forall_subset_singleton_of ?_ ?_ <;> compare_utilities
  · refine ⟨{((2 : Fin 4), (7 / 8 : ℝ)), ((0 : Fin 4), q 0)},
      {((2 : Fin 4), (7 / 8 : ℝ)), ((0 : Fin 4), q 0)},
      ?_, by simp, isFeasible_pair (by simp), ?_, ?_⟩
    · ext_contracts
    · subset_contracts
    · refine forall_subset_pair_of ?_ ?_ ?_ ?_ <;> compare_utilities

-- Agent `0` buys `ψ` and agent `1` buys `ω̂`: agent `0` buys `ω` from `3` at `7/8`.
private theorem complementaryInputs_not_isStable_zero_three (q : Fin 4 → ℝ) :
    ¬ complementaryInputs.IsStable (outcomeOf ({0, 3} : Finset (Fin 4)) q) := by
  intro hst
  have hir0 := utility_le_of_isIndividuallyRational hst.1 hst.2.1 (i := 0)
    (W := ∅) (by simp)
  simp_utility_at hir0
  have hir1 := utility_le_of_isIndividuallyRational hst.1 hst.2.1 (i := 1)
    (W := ∅) (by simp)
  simp_utility_at hir1
  refine hst.2.2 {((2 : Fin 4), (7 / 8 : ℝ))}
    (isBlock_of_forall_subset (by simp) (isFeasible_singleton _) (disjoint_outcomeOf (by simp)) ?_)
  intro a ha
  simp_agents_at ha
  rcases ha with rfl | rfl
  · refine ⟨{((2 : Fin 4), (7 / 8 : ℝ)), ((3 : Fin 4), q 3)},
      {((2 : Fin 4), (7 / 8 : ℝ))},
      ?_, by simp, isFeasible_singleton _, ?_, ?_⟩
    · ext_contracts
    · subset_contracts
    · refine forall_subset_pair_of ?_ ?_ ?_ ?_ <;> compare_utilities
  · refine ⟨{((2 : Fin 4), (7 / 8 : ℝ)), ((0 : Fin 4), q 0)},
      {((2 : Fin 4), (7 / 8 : ℝ)), ((0 : Fin 4), q 0)},
      ?_, by simp, isFeasible_pair (by simp), ?_, ?_⟩
    · ext_contracts
    · subset_contracts
    · refine forall_subset_pair_of ?_ ?_ ?_ ?_ <;> compare_utilities

-- Agent `0` buys `ω` alone, so at a price of at most `0`: it buys `ψ` from `2` at `7/8`.
private theorem complementaryInputs_not_isStable_two (q : Fin 4 → ℝ) :
    ¬ complementaryInputs.IsStable (outcomeOf ({2} : Finset (Fin 4)) q) := by
  intro hst
  have hir0 := utility_le_of_isIndividuallyRational hst.1 hst.2.1 (i := 0)
    (W := ∅) (by simp)
  simp_utility_at hir0
  refine hst.2.2 {((0 : Fin 4), (7 / 8 : ℝ))}
    (isBlock_of_forall_subset (by simp) (isFeasible_singleton _) (disjoint_outcomeOf (by simp)) ?_)
  intro a ha
  simp_agents_at ha
  rcases ha with rfl | rfl
  · refine ⟨{((0 : Fin 4), (7 / 8 : ℝ))},
      {((0 : Fin 4), (7 / 8 : ℝ))},
      ?_, by simp, isFeasible_singleton _, ?_, ?_⟩
    · ext_contracts
    · subset_contracts
    · refine forall_subset_singleton_of ?_ ?_ <;> compare_utilities
  · refine ⟨{((0 : Fin 4), (7 / 8 : ℝ)), ((2 : Fin 4), q 2)},
      {((0 : Fin 4), (7 / 8 : ℝ)), ((2 : Fin 4), q 2)},
      ?_, by simp, isFeasible_pair (by simp), ?_, ?_⟩
    · ext_contracts
    · subset_contracts
    · refine forall_subset_pair_of ?_ ?_ ?_ ?_ <;> compare_utilities

-- Agent `0` buys `ω` and agent `1` buys `ψ̂`: agent `0` buys `ψ` from `2` at `7/8`.
private theorem complementaryInputs_not_isStable_one_two (q : Fin 4 → ℝ) :
    ¬ complementaryInputs.IsStable (outcomeOf ({1, 2} : Finset (Fin 4)) q) := by
  intro hst
  have hir0 := utility_le_of_isIndividuallyRational hst.1 hst.2.1 (i := 0)
    (W := ∅) (by simp)
  simp_utility_at hir0
  have hir1 := utility_le_of_isIndividuallyRational hst.1 hst.2.1 (i := 1)
    (W := ∅) (by simp)
  simp_utility_at hir1
  refine hst.2.2 {((0 : Fin 4), (7 / 8 : ℝ))}
    (isBlock_of_forall_subset (by simp) (isFeasible_singleton _) (disjoint_outcomeOf (by simp)) ?_)
  intro a ha
  simp_agents_at ha
  rcases ha with rfl | rfl
  · refine ⟨{((0 : Fin 4), (7 / 8 : ℝ)), ((1 : Fin 4), q 1)},
      {((0 : Fin 4), (7 / 8 : ℝ))},
      ?_, by simp, isFeasible_singleton _, ?_, ?_⟩
    · ext_contracts
    · subset_contracts
    · refine forall_subset_pair_of ?_ ?_ ?_ ?_ <;> compare_utilities
  · refine ⟨{((0 : Fin 4), (7 / 8 : ℝ)), ((2 : Fin 4), q 2)},
      {((0 : Fin 4), (7 / 8 : ℝ)), ((2 : Fin 4), q 2)},
      ?_, by simp, isFeasible_pair (by simp), ?_, ?_⟩
    · ext_contracts
    · subset_contracts
    · refine forall_subset_pair_of ?_ ?_ ?_ ?_ <;> compare_utilities

-- Agent `0` buys both inputs, `ω` at a price of at most `1/2`: `3` sells `ω̂` to `1` at `5/8`.
private theorem complementaryInputs_not_isStable_zero_two_of_le (q : Fin 4 → ℝ) (hq : q 2 ≤ 1 / 2) :
    ¬ complementaryInputs.IsStable (outcomeOf ({0, 2} : Finset (Fin 4)) q) := by
  intro hst
  have hir0 := utility_le_of_isIndividuallyRational hst.1 hst.2.1 (i := 0)
    (W := ∅) (by simp)
  simp_utility_at hir0
  refine hst.2.2 {((3 : Fin 4), (5 / 8 : ℝ))}
    (isBlock_of_forall_subset (by simp) (isFeasible_singleton _) (disjoint_outcomeOf (by simp)) ?_)
  intro a ha
  simp_agents_at ha
  rcases ha with rfl | rfl
  · refine ⟨{((3 : Fin 4), (5 / 8 : ℝ)), ((2 : Fin 4), q 2)},
      {((3 : Fin 4), (5 / 8 : ℝ))},
      ?_, by simp, isFeasible_singleton _, ?_, ?_⟩
    · ext_contracts
    · subset_contracts
    · refine forall_subset_pair_of ?_ ?_ ?_ ?_ <;> compare_utilities
  · refine ⟨{((3 : Fin 4), (5 / 8 : ℝ))},
      {((3 : Fin 4), (5 / 8 : ℝ))},
      ?_, by simp, isFeasible_singleton _, ?_, ?_⟩
    · ext_contracts
    · subset_contracts
    · refine forall_subset_singleton_of ?_ ?_ <;> compare_utilities

-- Agent `0` buys both inputs, `ω` at a price above `1/2`: `2` sells `ψ̂` to `1` at `5/8`.
private theorem complementaryInputs_not_isStable_zero_two_of_lt (q : Fin 4 → ℝ) (hq : 1 / 2 < q 2) :
    ¬ complementaryInputs.IsStable (outcomeOf ({0, 2} : Finset (Fin 4)) q) := by
  intro hst
  have hir0 := utility_le_of_isIndividuallyRational hst.1 hst.2.1 (i := 0)
    (W := ∅) (by simp)
  simp_utility_at hir0
  refine hst.2.2 {((1 : Fin 4), (5 / 8 : ℝ))}
    (isBlock_of_forall_subset (by simp) (isFeasible_singleton _) (disjoint_outcomeOf (by simp)) ?_)
  intro a ha
  simp_agents_at ha
  rcases ha with rfl | rfl
  · refine ⟨{((1 : Fin 4), (5 / 8 : ℝ)), ((0 : Fin 4), q 0)},
      {((1 : Fin 4), (5 / 8 : ℝ))},
      ?_, by simp, isFeasible_singleton _, ?_, ?_⟩
    · ext_contracts
    · subset_contracts
    · refine forall_subset_pair_of ?_ ?_ ?_ ?_ <;> compare_utilities
  · refine ⟨{((1 : Fin 4), (5 / 8 : ℝ))},
      {((1 : Fin 4), (5 / 8 : ℝ))},
      ?_, by simp, isFeasible_singleton _, ?_, ?_⟩
    · ext_contracts
    · subset_contracts
    · refine forall_subset_singleton_of ?_ ?_ <;> compare_utilities

end ComplementaryInputsCases

-- The sets of trades of `complementaryInputs` in which no seller sells both of its trades.
private theorem complementaryInputs_cases :
    ∀ Ψ : Finset (Fin 4), ¬ ((0 ∈ Ψ ∧ 1 ∈ Ψ) ∨ (2 ∈ Ψ ∧ 3 ∈ Ψ)) →
      Ψ = ∅ ∨ Ψ = {0} ∨ Ψ = {1} ∨ Ψ = {2} ∨ Ψ = {3} ∨ Ψ = {0, 2} ∨ Ψ = {0, 3} ∨ Ψ = {1, 2} ∨
        Ψ = {1, 3} := by
  decide

/-- **Complementary inputs can rule out stable outcomes in a trading network.** In the trading
network with agents `i`, `j`, `k` and `l` and four trades, `ψ` and `ψ̂` sold by `k` to `i` and to
`j`, and `ω` and `ω̂` sold by `l` to `i` and to `j`, where `uᵢ(Ψ)` is `1` if `Ψ` contains `ψ` and
`ω` and `0` otherwise, `uⱼ(Ψ)` is `3/4` if `Ψ` contains `ψ̂` or `ω̂` and `0` otherwise, and `k`
and `l` value selling both of their trades at `-∞` and anything else at `0`
(`complementaryInputs`), no outcome is stable, and so there is no competitive equilibrium.

Source's version: Hatfield et al. give the example for Theorem 7 and Corollary 1, ruling out
outcomes whose trades are `{ψ, ω}`, `{ψ̂}` or `{ω̂}`; the proof here also rules out the other sets
of trades, by individual rationality or by blocks of the same kinds.

Source: J. W. Hatfield, S. D. Kominers, A. Nichifor, M. Ostrovsky and A. Westkamp, *Stability and
Competitive Equilibrium in Trading Networks*, Journal of Political Economy 121(5) (2013), 966–1005,
Section III.C, Example 2, p. 984, and Corollary 1, p. 985 (the published version, read). -/
theorem complementaryInputs_not_exists_isStable :
    (¬ ∃ A, complementaryInputs.IsStable A) ∧
      ¬ ∃ Ψ p, complementaryInputs.IsCompetitiveEquilibrium Ψ p := by
  have hns : ¬ ∃ A, complementaryInputs.IsStable A := by
    rintro ⟨A, hA⟩
    obtain ⟨q, hq⟩ := exists_eq_outcomeOf hA.1
    rw [hq] at hA
    generalize A.image Prod.fst = Ψ at hA
    by_cases hboth : (0 ∈ Ψ ∧ 1 ∈ Ψ) ∨ (2 ∈ Ψ ∧ 3 ∈ Ψ)
    · exact complementaryInputs_not_isStable_of_both q hboth hA
    rcases complementaryInputs_cases Ψ hboth with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact complementaryInputs_not_isStable_empty q hA
    · exact complementaryInputs_not_isStable_zero q hA
    · exact complementaryInputs_not_isStable_one q hA
    · exact complementaryInputs_not_isStable_two q hA
    · exact complementaryInputs_not_isStable_three q hA
    · rcases le_or_gt (q 2) (1 / 2) with h | h
      · exact complementaryInputs_not_isStable_zero_two_of_le q h hA
      · exact complementaryInputs_not_isStable_zero_two_of_lt q h hA
    · exact complementaryInputs_not_isStable_zero_three q hA
    · exact complementaryInputs_not_isStable_one_two q hA
    · exact complementaryInputs_not_isStable_one_three q hA
  exact ⟨hns, fun ⟨_, _, h⟩ => hns ⟨_, (isEfficient_and_isStable_of_isCompetitiveEquilibrium h).2⟩⟩

end Examples

end TUTradingNetwork

end MathlibExt.GameTheory.Matching.TradingNetwork
