/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Order.StrictTotalOrder
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Logic.Embedding.Basic

/-!
# House allocation and trading-cycles mechanisms

Pycia and Ünver's house allocation model: finitely many agents have strict preferences over
houses, and a mechanism maps each preference profile to a matching, a one-to-one assignment of
houses to agents (`I ↪ H`). A mechanism can be Pareto efficient (`IsParetoEfficient`) and group
strategy-proof (`IsGroupStrategyProof`). A structure of control rights (`ControlRights`) says, at
each submatching that leaves some agent unmatched, which unmatched agent controls each unmatched
house, as its owner or as its broker; it is consistent (`ControlRights.IsConsistent`) when it meets
the source's requirements R1–R6. The trading-cycles algorithm (`ControlRights.tcSubmatching`)
matches agents along cycles in which houses point to the agents who control them and agents to
their most preferred houses, and a trading-cycles mechanism (`IsTradingCyclesMechanism`) is one
whose outcomes are those of the algorithm for some consistent structure. With more houses than
agents, the algorithm matches every agent within `|I|` rounds, one house each
(`ControlRights.exists_tcSubmatching_card_eq_some`, `ControlRights.isSubmatching_tcSubmatching`),
so every consistent structure gives a trading-cycles mechanism
(`ControlRights.isTradingCyclesMechanism_tcMechanism`).

## Main definitions

* `IsParetoEfficient` and `IsGroupStrategyProof`: Pareto-efficient and group strategy-proof
  mechanisms.
* `ControlRights` and `ControlRights.IsConsistent`: structures of control rights and their
  consistency.
* `ControlRights.tcSubmatching`: the trading-cycles algorithm.
* `IsTradingCyclesMechanism`: trading-cycles mechanisms.

## Implementation notes

A submatching is a map `σ : I → Option H` that gives distinct agents distinct houses
(`IsSubmatching`), `σ i = none` meaning that agent `i` is unmatched, and a submatching extends
another when it contains its pairs (`Extends`); a matching is an embedding `I ↪ H`. The control
rights and the steps of the algorithm are defined at every map `I → Option H`, and the requirements
R1–R6 constrain them only at submatchings. In a round, an agent with no most preferred house among
those he may point to points to nothing and receives nothing; with more houses than agents this
does not happen under requirement R1. Requirement R6 is stated for an agent `i' ≠ i`, as
the source's account of it implies: without that condition, no structure would be consistent with
two agents or more and more houses than agents.

## References

* M. Pycia and M. U. Ünver, *Incentive compatible allocation and exchange of discrete resources*,
  Theoretical Economics 12 (2017), 287–329, Sections 2 and 3.3.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.HouseAllocation

open MathlibExt.Order Function

variable {I H : Type*}

/-! ### Pareto efficiency and group strategy-proofness -/

/-- **Pareto-efficient house allocation mechanism.** Let `I` be a set of agents and `H` a set of
houses, each agent `i` having a strict preference `≻_i` over `H`, with weak version `⪰_i`. A
matching is a one-to-one map `μ : I → H`, and a mechanism `φ` maps each preference profile `≻` to
a matching `φ(≻)`. A matching `μ` is Pareto efficient at `≻` if no matching `ν` has
`ν(i) ⪰_i μ(i)` for every agent `i` and `ν(i) ≻_i μ(i)` for some agent `i`, and the mechanism is
Pareto efficient if all its outcomes are.

Source: introduced here, for the Pareto-efficient mechanisms of M. Pycia and M. U. Ünver,
"Incentive compatible allocation and exchange of discrete resources", Theoretical Economics 12
(2017), 287–329 (read in the published article on the Econometric Society's website),
Section 2.1 (p. 292), whose model has finitely many agents (p. 287) and at least as many houses
as agents (p. 291). -/
def IsParetoEfficient (φ : (I → StrictTotalOrder H) → I ↪ H) : Prop :=
  ∀ P : I → StrictTotalOrder H, ¬ ∃ ν : I ↪ H,
    (∀ i, ν i = φ P i ∨ (P i).lt (ν i) (φ P i)) ∧ ∃ i, (P i).lt (ν i) (φ P i)

open Classical in
/-- **Group strategy-proof house allocation mechanism.** Let `I` be a set of agents and `H` a set
of houses, each agent `i` having a strict preference `≻_i` over `H`, with weak version `⪰_i`, and
let a mechanism `φ` map each preference profile `≻` to a one-to-one map `φ(≻) : I → H`, agent
`i`'s house being `φ_i(≻)`. The mechanism is group strategy-proof if no set `J ⊆ I` of agents and
reports `≻'_J` give `φ_i(≻'_J, ≻_{-J}) ⪰_i φ_i(≻)` for every `i ∈ J` and
`φ_j(≻'_J, ≻_{-J}) ≻_j φ_j(≻)` for some `j ∈ J`.

Source: introduced here, for the group strategy-proof mechanisms of M. Pycia and M. U. Ünver,
"Incentive compatible allocation and exchange of discrete resources", Theoretical Economics 12
(2017), 287–329 (read in the published article on the Econometric Society's website),
Section 2.1 (p. 292), whose model has finitely many agents (p. 287) and at least as many houses
as agents (p. 291). -/
def IsGroupStrategyProof (φ : (I → StrictTotalOrder H) → I ↪ H) : Prop :=
  ∀ (P P' : I → StrictTotalOrder H) (J : Set I),
    ¬ ((∀ i ∈ J, φ (fun k => if k ∈ J then P' k else P k) i = φ P i ∨
          (P i).lt (φ (fun k => if k ∈ J then P' k else P k) i) (φ P i)) ∧
        ∃ j ∈ J, (P j).lt (φ (fun k => if k ∈ J then P' k else P k) j) (φ P j))

/-! ### Submatchings -/

-- A submatching gives distinct agents distinct houses; `σ i = none` means that `i` is unmatched.
def IsSubmatching (σ : I → Option H) : Prop :=
  ∀ i j h, σ i = some h → σ j = some h → i = j

-- House `h` is unmatched at `σ`.
def HouseUnmatched (σ : I → Option H) (h : H) : Prop :=
  ∀ i, σ i ≠ some h

-- `σ'` extends `σ`: it contains every pair of `σ`.
def Extends (σ σ' : I → Option H) : Prop :=
  ∀ i h, σ i = some h → σ' i = some h

/-! ### Control rights -/

-- The two kinds of control of a house: ownership and brokerage.
inductive ControlKind
  | ownership
  | brokerage
  deriving DecidableEq

-- A structure of control rights: at each map `σ`, the agent who controls each house and the kind
-- of control; at a submatching that is not a matching, every unmatched house is controlled by an
-- unmatched agent.
structure ControlRights (I H : Type*) where
  -- The agent `controller σ h` who controls house `h` at `σ`.
  controller : (I → Option H) → H → I
  -- The kind of control `kind σ h` of house `h` at `σ`.
  kind : (I → Option H) → H → ControlKind
  -- At a submatching that is not a matching, unmatched houses have unmatched controllers.
  controller_unmatched : ∀ σ, IsSubmatching σ → (∃ i, σ i = none) → ∀ h, HouseUnmatched σ h →
    σ (controller σ h) = none

namespace ControlRights

variable (cr : ControlRights I H)

-- Agent `i` controls the unmatched house `h` at `σ`.
def Controls (σ : I → Option H) (i : I) (h : H) : Prop :=
  HouseUnmatched σ h ∧ cr.controller σ h = i

-- Agent `i` owns the unmatched house `h` at `σ`.
def Owns (σ : I → Option H) (i : I) (h : H) : Prop :=
  cr.Controls σ i h ∧ cr.kind σ h = .ownership

-- Agent `i` brokers the unmatched house `h` at `σ`.
def Brokers (σ : I → Option H) (i : I) (h : H) : Prop :=
  cr.Controls σ i h ∧ cr.kind σ h = .brokerage

-- The structure meets Pycia and Ünver's requirements R1–R6, R6 for an agent `i' ≠ i`.
def IsConsistent [DecidableEq I] : Prop :=
  -- R1: at each submatching that is not a matching, at most one house is brokered.
  (∀ σ, IsSubmatching σ → (∃ i, σ i = none) → ∀ i i' h h',
    cr.Brokers σ i h → cr.Brokers σ i' h' → h = h') ∧
  -- R2: the only unmatched agent owns every unmatched house.
  (∀ σ, IsSubmatching σ → ∀ i, σ i = none → (∀ j, j ≠ i → σ j ≠ none) →
    ∀ h, HouseUnmatched σ h → cr.Owns σ i h) ∧
  -- R3: an agent who brokers a house controls no other house.
  (∀ σ, IsSubmatching σ → (∃ i, σ i = none) → ∀ i h h',
    cr.Brokers σ i h → cr.Controls σ i h' → h' = h) ∧
  -- R4–R6: for submatchings `σ ⊊ σ'`, `σ'` not a matching, and an agent `i` unmatched at `σ'`
  -- who owns at `σ` a house `h` unmatched at `σ'`.
  (∀ σ σ', IsSubmatching σ' → Extends σ σ' → σ ≠ σ' → (∃ j, σ' j = none) →
    ∀ i h, σ' i = none → HouseUnmatched σ' h → cr.Owns σ i h →
      -- R4: `i` owns `h` at `σ'`.
      cr.Owns σ' i h ∧
      -- R5: an agent unmatched at `σ'` who brokers at `σ` a house unmatched at `σ'` brokers
      -- it at `σ'`, or `i` owns it at `σ'`.
      (∀ i' h', cr.Brokers σ i' h' → σ' i' = none → HouseUnmatched σ' h' →
        cr.Brokers σ' i' h' ∨ cr.Owns σ' i h') ∧
      -- R6: an agent `i' ≠ i` unmatched at `σ'` who controls at `σ` a house `h'` unmatched at
      -- `σ'` owns `h` at `σ ∪ {(i, h')}`.
      (∀ i' h', i' ≠ i → σ' i' = none → HouseUnmatched σ' h' → cr.Controls σ i' h' →
        cr.Owns (Function.update σ i (some h')) i' h))

/-! ### The trading-cycles algorithm -/

open Classical in
-- The house of `S` that `p` ranks above every other house of `S`, if there is one.
noncomputable def favorite (p : StrictTotalOrder H) (S : Set H) : Option H :=
  if h : ∃ x ∈ S, ∀ y ∈ S, y ≠ x → p.lt x y then some (Classical.choose h) else none

open Classical in
-- The house agent `i` points to at `σ`: if he brokers a house, his favorite house among the
-- houses owned at `σ`; otherwise his favorite unmatched house.
noncomputable def target (P : I → StrictTotalOrder H) (σ : I → Option H) (i : I) : Option H :=
  if ∃ h, cr.Brokers σ i h then favorite (P i) {h | ∃ j, cr.Owns σ j h}
  else favorite (P i) {h | HouseUnmatched σ h}

-- The agent who controls the house `i` points to, or `i` if he points to none.
noncomputable def next (P : I → StrictTotalOrder H) (σ : I → Option H) (i : I) : I :=
  (cr.target P σ i).elim i (cr.controller σ)

-- The unmatched agents on a cycle of the pointing at `σ`.
def cycleAgents (P : I → StrictTotalOrder H) (σ : I → Option H) : Set I :=
  {i | σ i = none ∧ i ∈ periodicPts (cr.next P σ)}

open Classical in
-- One round: every unmatched agent on a cycle receives the house he points to.
noncomputable def round (P : I → StrictTotalOrder H) (σ : I → Option H) : I → Option H :=
  fun i => if i ∈ cr.cycleAgents P σ then cr.target P σ i else σ i

-- The submatching after `n` rounds of the trading-cycles algorithm, from the empty one.
noncomputable def tcSubmatching (P : I → StrictTotalOrder H) (n : ℕ) : I → Option H :=
  (cr.round P)^[n] fun _ => none

end ControlRights

/-- **Trading-cycles mechanism.** Let `I` be a finite set of agents and `H` a set of houses, each
agent `i` having a strict preference `≻_i` over `H`. A submatching is a one-to-one map `σ` from a
set `I_σ ⊆ I` of agents to `H`, with set of houses `H_σ`, `Ī_σ = I \ I_σ` and `H̄_σ = H \ H_σ`;
submatchings are ordered by inclusion of their graphs, and a submatching with `I_σ = I` is a
matching. A structure of control rights assigns to every submatching `σ` that is not a matching and
every `h ∈ H̄_σ` an agent `c_σ(h) ∈ Ī_σ`, who controls `h` at `σ`, and a type `b_σ(h)`: the agent
owns `h` if the type is ownership and brokers `h` if it is brokerage. It is consistent if:
- (R1) at each `σ` at most one house is brokered;
- (R2) if `i` is the only agent of `Ī_σ`, then `i` owns every house of `H̄_σ`;
- (R3) an agent who brokers a house at `σ` controls no other house at `σ`;
- for submatchings `σ ⊊ σ'`, `σ'` not a matching, and an agent `i ∈ Ī_{σ'}` who owns a house
  `h ∈ H̄_{σ'}` at `σ`: (R4) `i` owns `h` at `σ'`; (R5) if `i' ∈ Ī_{σ'}` brokers `h' ∈ H̄_{σ'}` at
  `σ`, then `i'` brokers `h'` at `σ'` or `i` owns `h'` at `σ'`; (R6) if an agent `i' ≠ i` of
  `Ī_{σ'}` controls `h' ∈ H̄_{σ'}` at `σ`, then `i'` owns `h` at `σ ∪ {(i, h')}`.

The trading-cycles algorithm starts from the empty submatching `σ_0`. In round `r`, every house of
`H̄_{σ_{r-1}}` points to the agent who controls it at `σ_{r-1}`, an agent who brokers a house
points to his most preferred house among the houses owned at `σ_{r-1}`, and every other agent of
`Ī_{σ_{r-1}}` points to his most preferred house of `H̄_{σ_{r-1}}`, an agent with no such house
pointing to none; every agent of `Ī_{σ_{r-1}}` on a cycle of this pointing receives the house he
points to, which gives `σ_r`. A mechanism `φ`, mapping each preference profile `≻` to a one-to-one
map `φ(≻) : I → H`, is a trading-cycles mechanism if, for some consistent structure of control
rights, the algorithm run on each profile `≻` for `|I|` rounds matches each agent `i` to `φ_i(≻)`.

Source: introduced here, for the trading-cycles mechanisms of M. Pycia and M. U. Ünver,
"Incentive compatible allocation and exchange of discrete resources", Theoretical Economics 12
(2017), 287–329 (read in the published article on the Econometric Society's website),
Section 3.3, Definitions 2 and 3, requirements R1–R6 and the trading-cycles algorithm
(pp. 296–298), which assume more houses than agents. The source states R6 without the condition
`i' ≠ i`, which its account of R6 implies ("when an agent `i` is matched with a house controlled by
`i'`") and without which no structure would be consistent with two agents or more. -/
def IsTradingCyclesMechanism [Fintype I] [DecidableEq I]
    (φ : (I → StrictTotalOrder H) → I ↪ H) : Prop :=
  ∃ cr : ControlRights I H, cr.IsConsistent ∧
    ∀ P i, cr.tcSubmatching P (Fintype.card I) i = some (φ P i)

namespace ControlRights

/-! ### The algorithm matches every agent -/

variable (cr : ControlRights I H)

-- A nonempty finite set of houses has a house that `p` ranks above all its other houses.
private theorem exists_best (p : StrictTotalOrder H) (s : Finset H) (hs : s.Nonempty) :
    ∃ x ∈ s, ∀ y ∈ s, y ≠ x → p.lt x y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · refine ⟨a, Finset.mem_insert_self _ _, fun y hy hya => ?_⟩
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hy
      exact absurd hy hya
    · obtain ⟨x, hx, hbest⟩ := ih hne
      by_cases hax : p.lt a x
      · refine ⟨a, Finset.mem_insert_self _ _, fun y hy hya => ?_⟩
        rcases Finset.mem_insert.1 hy with hy | hy
        · exact absurd hy hya
        · by_cases hyx : y = x
          · rw [hyx]
            exact hax
          · exact p.trans hax (hbest y hy hyx)
      · refine ⟨x, Finset.mem_insert_of_mem hx, fun y hy hyx => ?_⟩
        rcases Finset.mem_insert.1 hy with hy | hy
        · rw [hy] at hyx ⊢
          rcases p.total hyx with h | h
          · exact absurd h hax
          · exact h
        · exact hbest y hy hyx

-- `favorite` returns a house of the set that it ranks above the set's other houses.
theorem favorite_spec {p : StrictTotalOrder H} {S : Set H} {x : H} (hx : favorite p S = some x) :
    x ∈ S ∧ ∀ y ∈ S, y ≠ x → p.lt x y := by
  unfold favorite at hx
  split_ifs at hx with h
  · rw [← Option.some.inj hx]
    exact Classical.choose_spec h

-- `favorite` is the house of the set that `p` ranks above the set's other houses, if any.
theorem favorite_eq_some {p : StrictTotalOrder H} {S : Set H} {x : H} (hx : x ∈ S)
    (hbest : ∀ y ∈ S, y ≠ x → p.lt x y) : favorite p S = some x := by
  have h : ∃ x ∈ S, ∀ y ∈ S, y ≠ x → p.lt x y := ⟨x, hx, hbest⟩
  unfold favorite
  split_ifs
  obtain ⟨hc, hcbest⟩ := Classical.choose_spec h
  by_contra hne
  have hne' : Classical.choose h ≠ x := fun e => hne (congrArg some e)
  exact p.irrefl _ (p.trans (hcbest x hx (Ne.symm hne')) (hbest _ hc hne'))

-- `favorite` of a nonempty set of houses is some house, when there are finitely many houses.
theorem exists_favorite_eq_some [Finite H] (p : StrictTotalOrder H) {S : Set H}
    (hS : S.Nonempty) : ∃ x, favorite p S = some x := by
  classical
  have : Fintype H := Fintype.ofFinite H
  obtain ⟨x0, hx0⟩ := hS
  obtain ⟨x, hx, hbest⟩ := exists_best p (Finset.univ.filter (· ∈ S))
    ⟨x0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx0⟩⟩
  have h : ∃ x ∈ S, ∀ y ∈ S, y ≠ x → p.lt x y :=
    ⟨x, (Finset.mem_filter.1 hx).2, fun y hy hyx =>
      hbest y (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩) hyx⟩
  unfold favorite
  split_ifs
  exact ⟨_, rfl⟩

-- An agent's target, if any, is an unmatched house.
theorem target_unmatched {P : I → StrictTotalOrder H} {σ : I → Option H} {i : I} {h : H}
    (hh : cr.target P σ i = some h) : HouseUnmatched σ h := by
  unfold target at hh
  split_ifs at hh
  · obtain ⟨j, hj⟩ := (favorite_spec hh).1
    exact hj.1.1
  · exact (favorite_spec hh).1

open Classical in
-- With more houses than agents, fewer agents than houses are unmatched at any map.
theorem card_unmatched_lt [Fintype I] [Fintype H] {σ : I → Option H}
    (hIH : Fintype.card I < Fintype.card H) :
    (Finset.univ.filter fun i => σ i = none).card <
      (Finset.univ.filter fun h => HouseUnmatched σ h).card := by
  obtain ⟨h0⟩ : Nonempty H := Fintype.card_pos_iff.1 (lt_of_le_of_lt (Nat.zero_le _) hIH)
  have hsurj : (Finset.univ.filter fun h => ¬ HouseUnmatched σ h).card ≤
      (Finset.univ.filter fun i => ¬ σ i = none).card := by
    refine Finset.card_le_card_of_surjOn (fun i => (σ i).getD h0) fun h hh => ?_
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      HouseUnmatched, not_forall, not_not] at hh
    obtain ⟨i, hi⟩ := hh
    refine ⟨i, ?_, ?_⟩
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, hi]
      exact Option.some_ne_none h
    · simp only [hi, Option.getD_some]
  have hI := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset I))
    (fun i : I => σ i = none)
  have hH := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset H))
    (fun h : H => HouseUnmatched σ h)
  rw [Finset.card_univ] at hI hH
  omega

-- With more houses than agents, some house is unmatched at any map.
theorem exists_houseUnmatched [Fintype I] [Fintype H] {σ : I → Option H}
    (hIH : Fintype.card I < Fintype.card H) : ∃ h, HouseUnmatched σ h := by
  classical
  have hlt := card_unmatched_lt (σ := σ) hIH
  obtain ⟨h, hh⟩ := Finset.card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) hlt)
  exact ⟨h, (Finset.mem_filter.1 hh).2⟩

-- With more houses than agents, if some agent is unmatched, so is some house other than `h`.
theorem exists_houseUnmatched_ne [Fintype I] [Fintype H] {σ : I → Option H}
    (hIH : Fintype.card I < Fintype.card H) {i : I} (hi : σ i = none) (h : H) :
    ∃ h', HouseUnmatched σ h' ∧ h' ≠ h := by
  classical
  have hlt := card_unmatched_lt (σ := σ) hIH
  have hpos : 0 < (Finset.univ.filter fun i => σ i = none).card :=
    Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨h', hh', hne⟩ :=
    Finset.exists_mem_ne (s := Finset.univ.filter fun h => HouseUnmatched σ h) (by omega) h
  exact ⟨h', (Finset.mem_filter.1 hh').2, hne⟩

-- Under R1, with more houses than agents, an unmatched agent of a submatching points to a house.
theorem exists_target_eq_some [Fintype I] [Fintype H] [DecidableEq I] (hcons : cr.IsConsistent)
    (hIH : Fintype.card I < Fintype.card H) {P : I → StrictTotalOrder H} {σ : I → Option H}
    (hσ : IsSubmatching σ) {i : I} (hi : σ i = none) : ∃ h, cr.target P σ i = some h := by
  unfold target
  split_ifs with hb
  · obtain ⟨hb', hbroker⟩ := hb
    obtain ⟨h', hu, hne⟩ := exists_houseUnmatched_ne hIH hi hb'
    refine exists_favorite_eq_some _ ⟨h', cr.controller σ h', ⟨hu, rfl⟩, ?_⟩
    cases hk : cr.kind σ h'
    · rfl
    · exact absurd (hcons.1 σ hσ ⟨i, hi⟩ _ _ _ _ ⟨⟨hu, rfl⟩, hk⟩ hbroker) hne
  · obtain ⟨h', hu⟩ := exists_houseUnmatched (σ := σ) hIH
    exact exists_favorite_eq_some _ ⟨h', hu⟩

-- Under R1, with more houses than agents, an unmatched agent of a submatching points through his
-- target to an unmatched agent.
theorem next_unmatched [Fintype I] [Fintype H] [DecidableEq I] (hcons : cr.IsConsistent)
    (hIH : Fintype.card I < Fintype.card H) {P : I → StrictTotalOrder H} {σ : I → Option H}
    (hσ : IsSubmatching σ) {i : I} (hi : σ i = none) : σ (cr.next P σ i) = none := by
  obtain ⟨h, hh⟩ := cr.exists_target_eq_some hcons hIH hσ hi
  rw [next, hh]
  exact cr.controller_unmatched σ hσ ⟨i, hi⟩ h (cr.target_unmatched hh)

-- A map sending a nonempty set of a finite type into itself has a periodic point in the set.
private theorem exists_mem_periodicPts {α : Type*} [Finite α] {f : α → α} {R : Set α}
    (hR : ∀ x ∈ R, f x ∈ R) {x : α} (hx : x ∈ R) : ∃ y ∈ R, y ∈ periodicPts f := by
  have hiter : ∀ n, f^[n] x ∈ R := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [iterate_succ_apply']
      exact hR _ ih
  obtain ⟨m, n, hmn, heq⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => f^[n] x
  rcases lt_or_gt_of_ne hmn with hlt | hlt
  · refine ⟨f^[m] x, hiter m, mk_mem_periodicPts (Nat.sub_pos_of_lt hlt) ?_⟩
    change f^[n - m] (f^[m] x) = f^[m] x
    rw [← iterate_add_apply, Nat.sub_add_cancel hlt.le]
    exact heq.symm
  · refine ⟨f^[n] x, hiter n, mk_mem_periodicPts (Nat.sub_pos_of_lt hlt) ?_⟩
    change f^[m - n] (f^[n] x) = f^[n] x
    rw [← iterate_add_apply, Nat.sub_add_cancel hlt.le]
    exact heq

-- Under R1, with more houses than agents, a submatching with an unmatched agent has an
-- unmatched agent on a cycle.
theorem cycleAgents_nonempty [Fintype I] [Fintype H] [DecidableEq I] (hcons : cr.IsConsistent)
    (hIH : Fintype.card I < Fintype.card H) {P : I → StrictTotalOrder H} {σ : I → Option H}
    (hσ : IsSubmatching σ) (h : ∃ i, σ i = none) : (cr.cycleAgents P σ).Nonempty := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj, hper⟩ := exists_mem_periodicPts (R := {i | σ i = none})
    (fun x hx => cr.next_unmatched hcons hIH hσ hx) hi
  exact ⟨j, hj, hper⟩

-- One round keeps a submatching a submatching.
theorem isSubmatching_round {P : I → StrictTotalOrder H} {σ : I → Option H}
    (hσ : IsSubmatching σ) : IsSubmatching (cr.round P σ) := by
  intro i j h hi hj
  unfold round at hi hj
  split_ifs at hi hj with hci hcj hcj
  · have hni : cr.next P σ i = cr.controller σ h := by rw [next, hi]; rfl
    have hnj : cr.next P σ j = cr.controller σ h := by rw [next, hj]; rfl
    obtain ⟨m, hm, hpi⟩ := mem_periodicPts.1 hci.2
    obtain ⟨n, hn, hpj⟩ := mem_periodicPts.1 hcj.2
    exact hpi.eq_of_apply_eq hpj hm hn (hni.trans hnj.symm)
  · exact absurd hj (cr.target_unmatched hi j)
  · exact absurd hi (cr.target_unmatched hj i)
  · exact hσ i j h hi hj

-- A round keeps the house of every matched agent.
theorem round_eq_of_ne_none {P : I → StrictTotalOrder H} {σ : I → Option H} {i : I}
    (hi : σ i ≠ none) : cr.round P σ i = σ i := by
  unfold round
  split_ifs with hc
  · exact absurd hc.1 hi
  · rfl

open Classical in
-- Under R1, with more houses than agents, a round leaves fewer agents unmatched when some agent
-- of a submatching is unmatched.
theorem card_unmatched_round_lt [Fintype I] [Fintype H] [DecidableEq I] (hcons : cr.IsConsistent)
    (hIH : Fintype.card I < Fintype.card H) {P : I → StrictTotalOrder H} {σ : I → Option H}
    (hσ : IsSubmatching σ) (h : ∃ i, σ i = none) :
    (Finset.univ.filter fun i => cr.round P σ i = none).card <
      (Finset.univ.filter fun i => σ i = none).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · obtain ⟨i, hi⟩ := cr.cycleAgents_nonempty hcons hIH hσ h
    obtain ⟨h', hh'⟩ := cr.exists_target_eq_some hcons hIH hσ hi.1
    refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi.1⟩, fun hmem => ?_⟩
    have hr := (Finset.mem_filter.1 hmem).2
    unfold round at hr
    split_ifs at hr with hc
    · rw [hh'] at hr
      exact Option.some_ne_none _ hr
    · exact hc hi
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_contra hne
    rw [cr.round_eq_of_ne_none hne] at hi
    exact hne hi

-- The submatching after `n + 1` rounds is one round after the submatching after `n` rounds.
theorem tcSubmatching_succ (P : I → StrictTotalOrder H) (n : ℕ) :
    cr.tcSubmatching P (n + 1) = cr.round P (cr.tcSubmatching P n) := by
  rw [tcSubmatching, tcSubmatching, iterate_succ_apply']

-- The algorithm's submatchings give distinct agents distinct houses.
theorem isSubmatching_tcSubmatching (P : I → StrictTotalOrder H) (n : ℕ) :
    IsSubmatching (cr.tcSubmatching P n) := by
  induction n with
  | zero =>
    intro i j h hi
    simp [tcSubmatching] at hi
  | succ n ih =>
    rw [tcSubmatching_succ]
    exact cr.isSubmatching_round ih

open Classical in
-- Under R1, with more houses than agents, at most `|I| - n` agents are unmatched after `n` rounds.
theorem card_unmatched_tcSubmatching_le [Fintype I] [Fintype H] [DecidableEq I]
    (hcons : cr.IsConsistent) (hIH : Fintype.card I < Fintype.card H)
    (P : I → StrictTotalOrder H) (n : ℕ) :
    (Finset.univ.filter fun i => cr.tcSubmatching P n i = none).card ≤ Fintype.card I - n := by
  induction n with
  | zero => simpa using Finset.card_filter_le Finset.univ _
  | succ n ih =>
    rw [tcSubmatching_succ]
    by_cases h : ∃ i, cr.tcSubmatching P n i = none
    · have := cr.card_unmatched_round_lt (P := P) hcons hIH (cr.isSubmatching_tcSubmatching P n) h
      omega
    · push Not at h
      have hempty : (Finset.univ.filter fun i =>
          cr.round P (cr.tcSubmatching P n) i = none) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, cr.round_eq_of_ne_none (h i)]
        exact h i
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _

-- Under R1, with more houses than agents, every agent is matched after `|I|` rounds.
theorem exists_tcSubmatching_card_eq_some [Fintype I] [Fintype H] [DecidableEq I]
    (hcons : cr.IsConsistent) (hIH : Fintype.card I < Fintype.card H)
    (P : I → StrictTotalOrder H) (i : I) :
    ∃ h, cr.tcSubmatching P (Fintype.card I) i = some h := by
  classical
  have hle := cr.card_unmatched_tcSubmatching_le hcons hIH P (Fintype.card I)
  rw [Nat.sub_self, Nat.le_zero, Finset.card_eq_zero] at hle
  cases hσ : cr.tcSubmatching P (Fintype.card I) i with
  | none =>
    have hmem : i ∈ Finset.univ.filter fun i => cr.tcSubmatching P (Fintype.card I) i = none :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hσ⟩
    rw [hle] at hmem
    exact absurd hmem (Finset.notMem_empty i)
  | some h => exact ⟨h, rfl⟩

-- The trading-cycles mechanism of a consistent structure, with more houses than agents.
noncomputable def tcMechanism [Fintype I] [Fintype H] [DecidableEq I] (hcons : cr.IsConsistent)
    (hIH : Fintype.card I < Fintype.card H) : (I → StrictTotalOrder H) → I ↪ H := fun P =>
  ⟨fun i => (cr.exists_tcSubmatching_card_eq_some hcons hIH P i).choose, fun i j hij => by
    have hi := (cr.exists_tcSubmatching_card_eq_some hcons hIH P i).choose_spec
    have hj := (cr.exists_tcSubmatching_card_eq_some hcons hIH P j).choose_spec
    have hij' : (cr.exists_tcSubmatching_card_eq_some hcons hIH P i).choose =
        (cr.exists_tcSubmatching_card_eq_some hcons hIH P j).choose := hij
    rw [← hij'] at hj
    exact cr.isSubmatching_tcSubmatching P _ i j _ hi hj⟩

-- Every consistent structure, with more houses than agents, gives a trading-cycles mechanism.
theorem isTradingCyclesMechanism_tcMechanism [Fintype I] [Fintype H] [DecidableEq I]
    (hcons : cr.IsConsistent) (hIH : Fintype.card I < Fintype.card H) :
    IsTradingCyclesMechanism (cr.tcMechanism hcons hIH) :=
  ⟨cr, hcons, fun P i => (cr.exists_tcSubmatching_card_eq_some hcons hIH P i).choose_spec⟩

end ControlRights

end MathlibExt.GameTheory.Matching.HouseAllocation
