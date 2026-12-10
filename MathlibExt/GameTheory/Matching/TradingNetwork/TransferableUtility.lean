/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Monoid.WithTop
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.WithTop
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Trading networks with transferable utility

A trading network has finitely many agents and trades. Each trade has a seller and a different
buyer, and a contract is a trade at a real price. Each agent values the sets of trades that involve
it, at a real number or at `⊥` (for `-∞`), and finitely when it has no trade; its utility for a set
of contracts is quasilinear (`TUTradingNetwork`, `utility`). An outcome, a feasible set of
contracts, is stable if it is individually rational and no nonempty feasible set of new contracts
is chosen by every agent it names (`IsStable`). If an arrangement `[Ψ; p]` is a competitive
equilibrium, then `Ψ` is efficient and its outcome is stable
(`isEfficient_and_isStable_of_isCompetitiveEquilibrium`), and strongly group stable outcomes are
stable (`IsStronglyGroupStable.isStable`).

## Main definitions

* `TUTradingNetwork`: a trading network with transferable utility.
* `IsStable`: stability of an outcome.

## Main results

* `isEfficient_and_isStable_of_isCompetitiveEquilibrium`: competitive equilibria are efficient and
  stable.
* `IsStronglyGroupStable.isStable`: strongly group stable outcomes are stable.

## Implementation notes

* The structure takes any types `I` and `Ω`. The notions and results that need finitely many
  agents or trades, such as demand, competitive equilibrium and efficiency, assume `Fintype I` or
  `Fintype Ω`.
* Contracts are pairs `(ω, p) : Ω × ℝ`. An agent chooses from any set `Y : Set (Ω × ℝ)` of
  contracts, such as all the contracts that prices make acceptable to it, among the feasible finite
  subsets of `Y` (`choice`). Outcomes and blocks are finite sets of contracts, as a feasible set has
  at most one contract for each trade.
* Valuations take values in `WithBot ℝ`, with `⊥` for `-∞`, and are summed there for efficiency
  (`IsEfficient`).
* An agent's utility for contracts at any prices is its utility for their trades at prices `p`,
  plus what it receives above `p` as a seller, less what it pays above `p` as a buyer
  (`priceGain`, `utility_eq_add_priceGain`). Summed over the agents, these gains cancel, as do the
  payments. So the trades of a competitive equilibrium maximize the total valuation, and the agents
  of a block of its outcome cannot all gain from it.

Public helpers: `Involves`, `IsFeasible`, `outcomeOf`, `contractsOf`, `agents`, `transfer`,
`utility`, `IsCandidate`, `choice`, `tradesOf`, `demand`, `IsIndividuallyRational`, `IsBlock`,
`IsStronglyGroupStable`, `IsCompetitiveEquilibrium`, `IsEfficient`, `priceGain`, `involves_seller`,
`involves_buyer`, `mem_agents`, `mem_contractsOf`, `mem_outcomeOf`, `isFeasible_outcomeOf`,
`exists_eq_outcomeOf`, `utility_contractsOf`, `utility_outcomeOf`, `utility_eq_add_priceGain`,
`exists_mem_choice`, `utility_lt_of_isBlock` and `ne_bot_of_mem_demand`.

## References

* J. W. Hatfield, S. D. Kominers, A. Nichifor, M. Ostrovsky and A. Westkamp, *Stability and
Competitive Equilibrium in Trading Networks*, Journal of Political Economy 121(5) (2013), 966–1005,
  Sections II–IV.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.TradingNetwork

open Finset

/-- **Trading networks with transferable utility.** A trading network has finitely many agents `I`
and trades `Ω`; the structure takes any types, and the notions and results that use finiteness
assume `Fintype I` or `Fintype Ω`. Each trade `ω` has a seller `s(ω)` and a buyer `b(ω) ≠ s(ω)`;
several trades may have the same seller and buyer, and trades may form cycles. A contract
`(ω, p_ω) : Ω × ℝ` is a trade at a price, and a set of contracts is feasible if no trade appears in
two of its contracts (`IsFeasible`); the outcome of an arrangement `[Ψ; p]`, a set of trades `Ψ`
with prices `p : Ω → ℝ`, is `κ([Ψ; p]) = {(ψ, p_ψ) : ψ ∈ Ψ}` (`outcomeOf`). Each agent `i` values
sets `Ψ` of trades at `uᵢ(Ψ) ∈ ℝ ∪ {-∞}`, depending only on the trades of `Ψ` that involve `i`, with
`uᵢ(∅)` finite, and its utility for a feasible `Y` is quasilinear:
`Uᵢ(Y) = uᵢ(τ(Y)) + ∑_{(ω, p_ω) ∈ Y_{i→}} p_ω - ∑_{(ω, p_ω) ∈ Y_{→i}} p_ω`, where `τ(Y)` is the set
of trades of `Y`, and `Y_{i→}` and `Y_{→i}` its contracts in which `i` sells and buys (`utility`).
The choice `Cᵢ(Y)` is the set of feasible `Z ⊆ Y_i` maximizing `Uᵢ(Z)` (`choice`), and the demand
`Dᵢ(p)` is the set of `Ψ ⊆ Ωᵢ` maximizing `Uᵢ(κ([Ψ; p]))` (`demand`).

Source: J. W. Hatfield, S. D. Kominers, A. Nichifor, M. Ostrovsky and A. Westkamp, *Stability and
Competitive Equilibrium in Trading Networks*, Journal of Political Economy 121(5) (2013), 966–1005,
Section II, pp. 972–974 (the published version, read). -/
structure TUTradingNetwork (I Ω : Type*) [DecidableEq I] where
  /-- The seller `s(ω)` of each trade. -/
  seller : Ω → I
  /-- The buyer `b(ω)` of each trade. -/
  buyer : Ω → I
  /-- No agent trades with itself. -/
  seller_ne_buyer : ∀ ω, seller ω ≠ buyer ω
  /-- The valuation `uᵢ` of each agent on sets of trades, `⊥` standing for `-∞`. -/
  val : I → Finset Ω → WithBot ℝ
  /-- Each valuation depends only on the agent's own trades. -/
  val_eq : ∀ i Ψ, val i Ψ = val i (Ψ.filter fun ω => seller ω = i ∨ buyer ω = i)
  /-- The outside option is finite. -/
  val_empty_ne_bot : ∀ i, val i ∅ ≠ ⊥

namespace TUTradingNetwork

variable {I Ω : Type*} [DecidableEq I] (N : TUTradingNetwork I Ω)

-- Agent `i` is the seller or the buyer of the trade `ω`.
def Involves (i : I) (ω : Ω) : Prop := N.seller ω = i ∨ N.buyer ω = i

instance (i : I) : DecidablePred (N.Involves i) := fun _ => instDecidableOr

-- A set of contracts `(ω, p_ω)` is feasible if no trade appears in two of its contracts.
def IsFeasible (Y : Set (Ω × ℝ)) : Prop := Set.InjOn Prod.fst Y

-- The outcome `κ([Ψ; p])` of the arrangement `[Ψ; p]`: the trades of `Ψ` at the prices `p`.
noncomputable def outcomeOf [DecidableEq Ω] (Ψ : Finset Ω) (p : Ω → ℝ) : Finset (Ω × ℝ) :=
  Ψ.image fun ω => (ω, p ω)

variable [DecidableEq Ω]

-- The contracts `Y_i` of `Y` in which `i` is the buyer or the seller.
def contractsOf (i : I) (Y : Finset (Ω × ℝ)) : Finset (Ω × ℝ) := Y.filter fun y => N.Involves i y.1

-- The agents `a(Y)` named in the contracts of `Y`.
def agents (Y : Finset (Ω × ℝ)) : Finset I := Y.biUnion fun y => {N.seller y.1, N.buyer y.1}

-- The net payment `∑_{Y_{i→}} p - ∑_{Y_{→i}} p` agent `i` receives on the contracts of `Y`.
def transfer (i : I) (Y : Finset (Ω × ℝ)) : ℝ :=
  ∑ y ∈ Y with N.seller y.1 = i, y.2 - ∑ y ∈ Y with N.buyer y.1 = i, y.2

-- The quasilinear utility `Uᵢ(Y) = uᵢ(τ(Y)) + ∑_{Y_{i→}} p - ∑_{Y_{→i}} p`, with `τ(Y)` the
-- trades of `Y`.
noncomputable def utility (i : I) (Y : Finset (Ω × ℝ)) : WithBot ℝ :=
  N.val i (Y.image Prod.fst) + (N.transfer i Y : WithBot ℝ)

-- `Z` is a feasible set of contracts of `Y` involving `i`: the sets among which `i` chooses.
def IsCandidate (i : I) (Y : Set (Ω × ℝ)) (Z : Finset (Ω × ℝ)) : Prop :=
  (↑Z ⊆ Y ∧ ∀ z ∈ Z, N.Involves i z.1) ∧ IsFeasible (↑Z : Set (Ω × ℝ))

-- The choice correspondence `Cᵢ(Y)`: the feasible `Z ⊆ Y_i` maximizing `Uᵢ(Z)`.
def choice (i : I) (Y : Set (Ω × ℝ)) : Set (Finset (Ω × ℝ)) :=
  {Z | N.IsCandidate i Y Z ∧ ∀ W, N.IsCandidate i Y W → N.utility i W ≤ N.utility i Z}

-- The trades `Ωᵢ` of agent `i`.
def tradesOf [Fintype Ω] (i : I) : Finset Ω := univ.filter (N.Involves i)

-- The demand correspondence `Dᵢ(p)`: the sets `Ψ ⊆ Ωᵢ` maximizing `Uᵢ([Ψ; p]) = Uᵢ(κ([Ψ; p]))`.
def demand [Fintype Ω] (i : I) (p : Ω → ℝ) : Set (Finset Ω) :=
  {Ψ | Ψ ⊆ N.tradesOf i ∧
    ∀ Φ ⊆ N.tradesOf i, N.utility i (outcomeOf Φ p) ≤ N.utility i (outcomeOf Ψ p)}

-- Individual rationality: `A_i ∈ Cᵢ(A)` for every agent `i`.
def IsIndividuallyRational (A : Finset (Ω × ℝ)) : Prop := ∀ i, N.contractsOf i A ∈ N.choice i ↑A

-- `Z` blocks `A`: it is nonempty, feasible and disjoint from `A`, and every choice from `Z ∪ A` of
-- every agent of `Z` contains its contracts of `Z`.
def IsBlock (A Z : Finset (Ω × ℝ)) : Prop :=
  Z.Nonempty ∧ IsFeasible (↑Z : Set (Ω × ℝ)) ∧ Disjoint Z A ∧
    ∀ i ∈ N.agents Z, ∀ Y ∈ N.choice i ↑(Z ∪ A), N.contractsOf i Z ⊆ Y

/-- **Stability and competitive equilibrium in trading networks.** An outcome `A` of a trading
network is stable if it is feasible and individually rational, `A_i ∈ Cᵢ(A)` for every agent `i`
(`IsIndividuallyRational`), and unblocked: there is no nonempty feasible `Z` with `Z ∩ A = ∅` such
that, for every agent `i` named in `Z`, every `Y ∈ Cᵢ(Z ∪ A)` contains `Z_i` (`IsBlock`). Beside it,
in the same terms:
* `A` is strongly group stable if it is individually rational and there is no nonempty feasible `Z`
  with `Z ∩ A = ∅` such that every agent `i` named in `Z` has a feasible `Yⁱ ⊆ Z ∪ A` with
  `Z ⊆ Yⁱ` and `Uᵢ(Yⁱ) > Uᵢ(A)` (`IsStronglyGroupStable`);
* an arrangement `[Ψ; p]` is a competitive equilibrium if `Ψᵢ ∈ Dᵢ(p)` for every agent `i`
  (`IsCompetitiveEquilibrium`);
* a set `Ψ` of trades is efficient if `∑ᵢ uᵢ(Ψ) ≥ ∑ᵢ uᵢ(Ψ')` for every `Ψ' ⊆ Ω` (`IsEfficient`).

Source: J. W. Hatfield, S. D. Kominers, A. Nichifor, M. Ostrovsky and A. Westkamp, *Stability and
Competitive Equilibrium in Trading Networks*, Journal of Political Economy 121(5) (2013), 966–1005,
Section II.C, Definitions 2 and 3, pp. 978–979, Section III.A, Theorem 2, p. 981, for
efficiency, and Section IV.A, Definition 6, p. 985 (the published version, read). -/
def IsStable (A : Finset (Ω × ℝ)) : Prop :=
  IsFeasible (↑A : Set (Ω × ℝ)) ∧ N.IsIndividuallyRational A ∧ ∀ Z, ¬ N.IsBlock A Z

-- Strong group stability: individual rationality, and no nonempty feasible `Z` disjoint from `A`
-- such that every agent of `Z` has a feasible `Y ⊆ Z ∪ A` containing `Z` that it prefers to `A`.
def IsStronglyGroupStable (A : Finset (Ω × ℝ)) : Prop :=
  IsFeasible (↑A : Set (Ω × ℝ)) ∧ N.IsIndividuallyRational A ∧
    ∀ Z : Finset (Ω × ℝ), Z.Nonempty → IsFeasible (↑Z : Set (Ω × ℝ)) → Disjoint Z A →
      ¬ ∀ i ∈ N.agents Z, ∃ Y : Finset (Ω × ℝ), IsFeasible (↑Y : Set (Ω × ℝ)) ∧ Y ⊆ Z ∪ A ∧
        Z ⊆ Y ∧ N.utility i A < N.utility i Y

-- A competitive equilibrium: an arrangement `[Ψ; p]` with `Ψᵢ ∈ Dᵢ(p)` for every agent `i`.
def IsCompetitiveEquilibrium [Fintype Ω] (Ψ : Finset Ω) (p : Ω → ℝ) : Prop :=
  ∀ i, Ψ.filter (N.Involves i) ∈ N.demand i p

-- An efficient set of trades: it maximizes the total valuation `∑ᵢ uᵢ`.
def IsEfficient [Fintype I] (Ψ : Finset Ω) : Prop :=
  ∀ Ψ' : Finset Ω, ∑ i, N.val i Ψ' ≤ ∑ i, N.val i Ψ

/-! ### Utilities -/

variable {N}

omit [DecidableEq Ω] in
theorem involves_seller (ω : Ω) : N.Involves (N.seller ω) ω := Or.inl rfl

omit [DecidableEq Ω] in
theorem involves_buyer (ω : Ω) : N.Involves (N.buyer ω) ω := Or.inr rfl

omit [DecidableEq Ω] in
theorem mem_agents {Y : Finset (Ω × ℝ)} {i : I} : i ∈ N.agents Y ↔ ∃ y ∈ Y, N.Involves i y.1 := by
  simp only [agents, mem_biUnion, mem_insert, mem_singleton, Involves]
  exact exists_congr fun y => and_congr_right fun _ => by constructor <;> rintro (h | h) <;>
    first | exact Or.inl h.symm | exact Or.inr h.symm

omit [DecidableEq Ω] in
theorem mem_contractsOf {Y : Finset (Ω × ℝ)} {i : I} {y : Ω × ℝ} :
    y ∈ N.contractsOf i Y ↔ y ∈ Y ∧ N.Involves i y.1 := mem_filter

theorem mem_outcomeOf {Ψ : Finset Ω} {p : Ω → ℝ} {z : Ω × ℝ} :
    z ∈ outcomeOf Ψ p ↔ z.1 ∈ Ψ ∧ z.2 = p z.1 := by
  simp only [outcomeOf, mem_image]
  constructor
  · rintro ⟨ω, hω, rfl⟩
    exact ⟨hω, rfl⟩
  · rintro ⟨h1, h2⟩
    exact ⟨z.1, h1, Prod.ext rfl h2.symm⟩

private theorem image_fst_outcomeOf (Ψ : Finset Ω) (p : Ω → ℝ) :
    (outcomeOf Ψ p).image Prod.fst = Ψ := by
  simp [outcomeOf, image_image, Function.comp_def]

theorem isFeasible_outcomeOf (Ψ : Finset Ω) (p : Ω → ℝ) :
    IsFeasible (↑(outcomeOf Ψ p) : Set (Ω × ℝ)) := by
  intro x hx y hy hxy
  rw [mem_coe, mem_outcomeOf] at hx hy
  exact Prod.ext hxy (by rw [hx.2, hy.2, hxy])

private theorem eq_outcomeOf_of_subset {Y : Finset (Ω × ℝ)} {Ψ : Finset Ω} {p : Ω → ℝ}
    (h : Y ⊆ outcomeOf Ψ p) : Y = outcomeOf (Y.image Prod.fst) p := by
  ext z
  rw [mem_outcomeOf, mem_image]
  constructor
  · intro hz
    exact ⟨⟨z, hz, rfl⟩, (mem_outcomeOf.1 (h hz)).2⟩
  · rintro ⟨⟨y, hy, hyz⟩, hz⟩
    have hy' := (mem_outcomeOf.1 (h hy)).2
    have : y = z := Prod.ext hyz (by rw [hy', hz, hyz])
    exact this ▸ hy

-- A feasible set of contracts is the outcome of its trades at some prices.
theorem exists_eq_outcomeOf {A : Finset (Ω × ℝ)} (hA : IsFeasible (↑A : Set (Ω × ℝ))) :
    ∃ q : Ω → ℝ, A = outcomeOf (A.image Prod.fst) q := by
  classical
  refine ⟨fun ω => if h : ∃ a ∈ A, a.1 = ω then (Classical.choose h).2 else 0, ?_⟩
  ext z
  rw [mem_outcomeOf, mem_image]
  constructor
  · intro hz
    have h : ∃ a ∈ A, a.1 = z.1 := ⟨z, hz, rfl⟩
    have hc := Classical.choose_spec h
    have heq : Classical.choose h = z := hA (mem_coe.2 hc.1) (mem_coe.2 hz) hc.2
    refine ⟨⟨z, hz, rfl⟩, ?_⟩
    simp only [h, ↓reduceDIte, heq]
  · rintro ⟨⟨a, ha, haz⟩, hz⟩
    have h : ∃ a ∈ A, a.1 = z.1 := ⟨a, ha, haz⟩
    simp only [h, ↓reduceDIte] at hz
    have hc := Classical.choose_spec h
    have : Classical.choose h = z := Prod.ext hc.2 hz.symm
    exact this ▸ hc.1

private theorem contractsOf_outcomeOf (i : I) (Ψ : Finset Ω) (p : Ω → ℝ) :
    N.contractsOf i (outcomeOf Ψ p) = outcomeOf (Ψ.filter (N.Involves i)) p := by
  ext z
  simp only [mem_contractsOf, mem_outcomeOf, mem_filter]
  tauto

omit [DecidableEq Ω] in
private theorem transfer_eq_sum (i : I) (Y : Finset (Ω × ℝ)) :
    N.transfer i Y = ∑ y ∈ Y, ((if N.seller y.1 = i then y.2 else 0) -
      (if N.buyer y.1 = i then y.2 else 0)) := by
  rw [transfer, sum_sub_distrib, sum_filter, sum_filter]

theorem utility_contractsOf (i : I) (Y : Finset (Ω × ℝ)) :
    N.utility i (N.contractsOf i Y) = N.utility i Y := by
  have hval : N.val i ((N.contractsOf i Y).image Prod.fst) = N.val i (Y.image Prod.fst) := by
    rw [N.val_eq i (Y.image Prod.fst), filter_image]
    rfl
  have htr : N.transfer i (N.contractsOf i Y) = N.transfer i Y := by
    rw [transfer_eq_sum, transfer_eq_sum, contractsOf, sum_filter]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : N.Involves i y.1
    · simp only [h, ↓reduceIte]
    · simp only [Involves, not_or] at h
      simp [h.1, h.2]
  rw [utility, utility, hval, htr]

theorem utility_outcomeOf (i : I) (Ψ : Finset Ω) (p : Ω → ℝ) :
    N.utility i (outcomeOf Ψ p) = N.val i Ψ +
      ((∑ ω ∈ Ψ with N.seller ω = i, p ω - ∑ ω ∈ Ψ with N.buyer ω = i, p ω : ℝ) : WithBot ℝ) := by
  have hinj : Set.InjOn (fun ω => (ω, p ω)) (↑Ψ : Set Ω) := fun a _ b _ h => (Prod.ext_iff.1 h).1
  rw [utility, image_fst_outcomeOf, transfer, outcomeOf, filter_image, filter_image,
    sum_image (hinj.mono (coe_subset.2 (filter_subset _ _))),
    sum_image (hinj.mono (coe_subset.2 (filter_subset _ _)))]

private theorem utility_outcomeOf_filter (i : I) (Ψ : Finset Ω) (p : Ω → ℝ) :
    N.utility i (outcomeOf (Ψ.filter (N.Involves i)) p) = N.utility i (outcomeOf Ψ p) := by
  rw [← contractsOf_outcomeOf, utility_contractsOf]

private theorem utility_outcomeOf_empty (i : I) (p : Ω → ℝ) :
    N.utility i (outcomeOf ∅ p) = N.val i ∅ := by
  simp [utility_outcomeOf]

-- The gain of agent `i` on the contracts of `Y` over the prices `p`.
def priceGain (i : I) (Y : Finset (Ω × ℝ)) (p : Ω → ℝ) : ℝ :=
  ∑ y ∈ Y, ((if N.seller y.1 = i then y.2 - p y.1 else 0) -
    (if N.buyer y.1 = i then y.2 - p y.1 else 0))

theorem utility_eq_add_priceGain {Y : Finset (Ω × ℝ)} (hY : IsFeasible (↑Y : Set (Ω × ℝ)))
    (i : I) (p : Ω → ℝ) :
    N.utility i Y =
      N.utility i (outcomeOf (Y.image Prod.fst) p) + (N.priceGain i Y p : WithBot ℝ) := by
  rw [utility_outcomeOf, utility, add_assoc, ← WithBot.coe_add]
  congr 2
  rw [filter_image, filter_image, sum_image (hY.mono (coe_subset.2 (filter_subset _ _))),
    sum_image (hY.mono (coe_subset.2 (filter_subset _ _))), transfer_eq_sum, priceGain, sum_filter,
    sum_filter, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  split_ifs <;> ring

/-! ### Prices cancel -/

omit [DecidableEq Ω] in
-- Summed over all agents, the signed sums of the sellers and the buyers cancel.
private theorem sum_sum_sub_sum_eq_zero [Fintype I] {α : Type*} (Y : Finset α) (key : α → Ω)
    (f : α → ℝ) :
    ∑ i, (∑ y ∈ Y with N.seller (key y) = i, f y - ∑ y ∈ Y with N.buyer (key y) = i, f y) = 0 := by
  rw [sum_sub_distrib, sum_fiberwise Y (fun y => N.seller (key y)) f,
    sum_fiberwise Y (fun y => N.buyer (key y)) f, sub_self]

omit [DecidableEq Ω] in
private theorem sum_priceGain_eq_zero [Fintype I] (Y : Finset (Ω × ℝ)) (p : Ω → ℝ) :
    ∑ i, N.priceGain i Y p = 0 := by
  have h := sum_sum_sub_sum_eq_zero (N := N) Y Prod.fst fun y => y.2 - p y.1
  simp only [sum_filter] at h
  rw [← h]
  refine sum_congr rfl fun i _ => ?_
  rw [priceGain, sum_sub_distrib]

omit [DecidableEq Ω] in
private theorem priceGain_eq_zero_of_notMem_agents {Y : Finset (Ω × ℝ)} {i : I} (h : i ∉ N.agents Y)
    (p : Ω → ℝ) : N.priceGain i Y p = 0 := by
  refine sum_eq_zero fun y hy => ?_
  have hy' : ¬ N.Involves i y.1 := fun hi => h (mem_agents.2 ⟨y, hy, hi⟩)
  simp only [Involves, not_or] at hy'
  simp [hy'.1, hy'.2]

/-! ### Choices from finite sets -/

omit [DecidableEq Ω] in
private theorem isCandidate_contractsOf {A : Finset (Ω × ℝ)} (hA : IsFeasible (↑A : Set (Ω × ℝ)))
    {Y : Set (Ω × ℝ)} (hAY : ↑A ⊆ Y) (i : I) : N.IsCandidate i Y (N.contractsOf i A) :=
  ⟨⟨fun _ hz => hAY (mem_filter.1 hz).1, fun _ hz => (mem_filter.1 hz).2⟩,
    hA.mono (coe_subset.2 (filter_subset _ _))⟩

theorem exists_mem_choice (i : I) (Y : Finset (Ω × ℝ)) : ∃ Z, Z ∈ N.choice i ↑Y := by
  classical
  set S := (N.contractsOf i Y).powerset.filter
    fun W : Finset (Ω × ℝ) => IsFeasible (↑W : Set (Ω × ℝ))
  have hS : S.Nonempty := ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, by simp [IsFeasible]⟩⟩
  obtain ⟨Z, hZ, hmax⟩ := exists_max_image S (N.utility i) hS
  have hmem : ∀ W, W ∈ S ↔ N.IsCandidate i ↑Y W := fun W => by
    simp only [S, mem_filter, mem_powerset, IsCandidate, contractsOf, subset_iff, mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun z hz => (h1 hz).1, fun z hz => (h1 hz).2⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨fun z hz => ⟨h1 hz, h2 z hz⟩, h3⟩
  exact ⟨Z, (hmem Z).1 hZ, fun W hW => hmax W ((hmem W).2 hW)⟩

theorem utility_lt_of_isBlock {A Z : Finset (Ω × ℝ)} (hA : IsFeasible (↑A : Set (Ω × ℝ)))
    (hZ : N.IsBlock A Z) {i : I} (hi : i ∈ N.agents Z) {Y : Finset (Ω × ℝ)}
    (hY : Y ∈ N.choice i ↑(Z ∪ A)) : N.contractsOf i Z ⊆ Y ∧ N.utility i A < N.utility i Y := by
  have hcand := isCandidate_contractsOf (N := N) hA (Y := ↑(Z ∪ A)) (by simp) i
  refine ⟨hZ.2.2.2 i hi Y hY, ?_⟩
  rw [← utility_contractsOf]
  by_contra hle
  have hmem : N.contractsOf i A ∈ N.choice i ↑(Z ∪ A) :=
    ⟨hcand, fun W hW => (hY.2 W hW).trans (not_lt.1 hle)⟩
  obtain ⟨z, hz, hzi⟩ := mem_agents.1 hi
  have hzA := mem_filter.1 (hZ.2.2.2 i hi _ hmem (mem_contractsOf.2 ⟨hz, hzi⟩))
  exact disjoint_left.1 hZ.2.2.1 hz hzA.1

/-! ### Competitive equilibria are efficient and stable -/

-- From `a < b + g` and `b ≤ a` with `a` finite, the gain `g` is positive.
private theorem pos_of_lt_add_coe {a b : WithBot ℝ} {g : ℝ} (ha : a ≠ ⊥)
    (h : a < b + (g : WithBot ℝ))
    (hb : b ≤ a) : 0 < g := by
  obtain ⟨x, rfl⟩ := WithBot.ne_bot_iff_exists.1 ha
  induction b using WithBot.recBotCoe with
  | bot => simp at h
  | coe y =>
    rw [← WithBot.coe_add, WithBot.coe_lt_coe] at h
    rw [WithBot.coe_le_coe] at hb
    linarith

theorem ne_bot_of_mem_demand [Fintype Ω] {i : I} {p : Ω → ℝ} {Ψ : Finset Ω}
    (h : Ψ ∈ N.demand i p) : N.utility i (outcomeOf Ψ p) ≠ ⊥ := by
  have := h.2 ∅ (empty_subset _)
  rw [utility_outcomeOf_empty] at this
  exact fun hb => N.val_empty_ne_bot i (le_bot_iff.1 (hb ▸ this))

private theorem isEfficient_of_isCompetitiveEquilibrium [Fintype I] [Fintype Ω] {Ψ : Finset Ω}
    {p : Ω → ℝ} (h : N.IsCompetitiveEquilibrium Ψ p) : N.IsEfficient Ψ := by
  intro Ψ'
  have hle : ∀ i, N.utility i (outcomeOf Ψ' p) ≤ N.utility i (outcomeOf Ψ p) := fun i => by
    rw [← utility_outcomeOf_filter i Ψ', ← utility_outcomeOf_filter i Ψ]
    exact (h i).2 _ (fun ω hω => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hω).2⟩)
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => hle i
  simp only [utility_outcomeOf, sum_add_distrib, ← WithBot.coe_sum] at hsum
  have h0 : ∀ Φ : Finset Ω,
      ∑ i, (∑ ω ∈ Φ with N.seller ω = i, p ω - ∑ ω ∈ Φ with N.buyer ω = i, p ω) = 0 :=
    fun Φ => sum_sum_sub_sum_eq_zero Φ id p
  simpa only [h0, WithBot.coe_zero, add_zero] using hsum

private theorem isStable_outcomeOf_of_isCompetitiveEquilibrium [Finite I] [Fintype Ω]
    {Ψ : Finset Ω} {p : Ω → ℝ} (h : N.IsCompetitiveEquilibrium Ψ p) :
    N.IsStable (outcomeOf Ψ p) := by
  have := Fintype.ofFinite I
  set A := outcomeOf Ψ p with hAdef
  have hA : IsFeasible (↑A : Set (Ω × ℝ)) := isFeasible_outcomeOf Ψ p
  -- `Uᵢ(A)` is the demanded utility.
  have hUA : ∀ i, N.utility i A = N.utility i (outcomeOf (Ψ.filter (N.Involves i)) p) := fun i => by
    rw [utility_outcomeOf_filter]
  refine ⟨hA, fun i => ⟨isCandidate_contractsOf hA subset_rfl i, fun W hW => ?_⟩, fun Z hZ => ?_⟩
  · -- individual rationality
    rw [eq_outcomeOf_of_subset (Ψ := Ψ) (p := p) (coe_subset.1 hW.1.1), utility_contractsOf, hUA]
    refine (h i).2 _ fun ω hω => ?_
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hω
    exact mem_filter.2 ⟨mem_univ _, hW.1.2 y hy⟩
  · -- no block: every agent of `Z` gains on `Z` at the prices `p`, and these gains add up to `0`.
    have hgain : ∀ i ∈ N.agents Z, 0 < N.priceGain i Z p := fun i hi => by
      obtain ⟨Y, hY⟩ := N.exists_mem_choice i (Z ∪ A)
      obtain ⟨hZY, hlt⟩ := utility_lt_of_isBlock hA hZ hi hY
      have hYfeas : IsFeasible (↑Y : Set (Ω × ℝ)) := hY.1.2
      have hYsub : Y ⊆ Z ∪ A := by exact_mod_cast hY.1.1.1
      -- the gains on `Y` are the gains on `Z`
      have hg : N.priceGain i Y p = N.priceGain i Z p := by
        have hzero : ∀ y, ¬ N.Involves i y.1 ∨ y ∈ A →
            ((if N.seller y.1 = i then y.2 - p y.1 else 0) -
              (if N.buyer y.1 = i then y.2 - p y.1 else 0)) = 0 := by
          rintro y (hy | hy)
          · simp only [Involves, not_or] at hy
            simp [hy.1, hy.2]
          · rw [(mem_outcomeOf.1 hy).2]
            simp
        rw [priceGain, priceGain]
        calc _ = ∑ y ∈ Y ∪ Z, ((if N.seller y.1 = i then y.2 - p y.1 else 0) -
              (if N.buyer y.1 = i then y.2 - p y.1 else 0)) :=
              sum_subset subset_union_left fun y hy hyY => hzero y (Or.inl fun hi' =>
                hyY (hZY (mem_contractsOf.2 ⟨(mem_union.1 hy).resolve_left hyY, hi'⟩)))
          _ = _ := (sum_subset subset_union_right fun y hy hyZ => hzero y (Or.inr
              ((mem_union.1 (hYsub ((mem_union.1 hy).resolve_right hyZ))).resolve_left hyZ))).symm
      rw [utility_eq_add_priceGain hYfeas i p, hg] at hlt
      have hdem : N.utility i (outcomeOf (Y.image Prod.fst) p) ≤ N.utility i A := by
        rw [hUA]
        refine (h i).2 _ fun ω hω => ?_
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hω
        exact mem_filter.2 ⟨mem_univ _, hY.1.1.2 y hy⟩
      exact pos_of_lt_add_coe (by rw [hUA]; exact ne_bot_of_mem_demand (h i)) hlt hdem
    have hsum := N.sum_priceGain_eq_zero Z p
    rw [← sum_subset (subset_univ (N.agents Z))
      fun i _ hi => priceGain_eq_zero_of_notMem_agents hi p] at hsum
    obtain ⟨z, hz⟩ := hZ.1
    have hne : (N.agents Z).Nonempty := ⟨N.seller z.1, mem_agents.2 ⟨z, hz, involves_seller _⟩⟩
    exact (sum_pos hgain hne).ne' hsum

/-- **Competitive equilibria in trading networks are efficient and stable.** If an arrangement
`[Ψ; p]` of a trading network is a competitive equilibrium, then `Ψ` is efficient and the outcome
`κ([Ψ; p])` is stable. Neither part needs any assumption on preferences.

Source's version: Hatfield et al. state the two parts as Theorems 2 and 5, and note that Theorem 5
does not rely on full substitutability.

Source: J. W. Hatfield, S. D. Kominers, A. Nichifor, M. Ostrovsky and A. Westkamp, *Stability and
Competitive Equilibrium in Trading Networks*, Journal of Political Economy 121(5) (2013), 966–1005,
Section III.A, Theorem 2, p. 981, Section III.B, Theorem 5, pp. 981–982, and Appendix A, the proofs
of Theorems 2 and 5, pp. 998 and 1000 (the published version, read). -/
theorem isEfficient_and_isStable_of_isCompetitiveEquilibrium [Fintype I] [Fintype Ω]
    {Ψ : Finset Ω} {p : Ω → ℝ} (h : N.IsCompetitiveEquilibrium Ψ p) :
    N.IsEfficient Ψ ∧ N.IsStable (outcomeOf Ψ p) :=
  ⟨isEfficient_of_isCompetitiveEquilibrium h, isStable_outcomeOf_of_isCompetitiveEquilibrium h⟩

/-! ### Strongly group stable outcomes are stable -/

/-- **Strongly group stable outcomes in trading networks are stable.** Every strongly group stable
outcome of a trading network is stable.

Source's version: Hatfield et al. state it as the first part of Theorem 8, whose second part puts
the outcome in the core, and call the theorem immediate.

Source: J. W. Hatfield, S. D. Kominers, A. Nichifor, M. Ostrovsky and A. Westkamp, *Stability and
Competitive Equilibrium in Trading Networks*, Journal of Political Economy 121(5) (2013), 966–1005,
Section IV.A, Definition 6, p. 985, and Theorem 8, p. 986 (the published version, read). -/
theorem IsStronglyGroupStable.isStable {A : Finset (Ω × ℝ)} (h : N.IsStronglyGroupStable A) :
    N.IsStable A := by
  refine ⟨h.1, h.2.1, fun Z hZ => h.2.2 Z hZ.1 hZ.2.1 hZ.2.2.1 fun i hi => ?_⟩
  obtain ⟨Y, hY⟩ := N.exists_mem_choice i (Z ∪ A)
  obtain ⟨hZY, hlt⟩ := utility_lt_of_isBlock h.1 hZ hi hY
  have hYsub : Y ⊆ Z ∪ A := by exact_mod_cast hY.1.1.1
  refine ⟨Y ∪ Z, ?_, union_subset hYsub subset_union_left, subset_union_right, ?_⟩
  · -- `Y ∪ Z` is feasible: a contract of `Z` with a trade of `i` is in `Y`.
    intro x hx y hy hxy
    have key : ∀ {x y : Ω × ℝ}, x ∈ Y → y ∈ Z → x.1 = y.1 → x = y := fun {x y} hx hy hxy =>
      hY.1.2 (mem_coe.2 hx) (mem_coe.2 (hZY (mem_contractsOf.2 ⟨hy, hxy ▸ hY.1.1.2 x hx⟩))) hxy
    rcases mem_union.1 (mem_coe.1 hx) with hx' | hx' <;>
      rcases mem_union.1 (mem_coe.1 hy) with hy' | hy'
    · exact hY.1.2 (mem_coe.2 hx') (mem_coe.2 hy') hxy
    · exact key hx' hy' hxy
    · exact (key hy' hx' hxy.symm).symm
    · exact hZ.2.1 (mem_coe.2 hx') (mem_coe.2 hy') hxy
  · -- `Uᵢ(Y ∪ Z) = Uᵢ(Y)`, as `i`'s contracts of `Z` are in `Y`.
    have : N.contractsOf i (Y ∪ Z) = Y := by
      ext y
      rw [mem_contractsOf, mem_union]
      constructor
      · rintro ⟨hy | hy, hi⟩
        · exact hy
        · exact hZY (mem_contractsOf.2 ⟨hy, hi⟩)
      · exact fun hy => ⟨Or.inl hy, hY.1.1.2 y hy⟩
    rw [← utility_contractsOf i (Y ∪ Z), this]
    exact hlt

end TUTradingNetwork

end MathlibExt.GameTheory.Matching.TradingNetwork
