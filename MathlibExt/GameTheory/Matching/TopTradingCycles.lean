/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.Matching.HousingMarket
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Order.Lattice.Nat
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Top trading cycles for housing markets

Gale's top trading cycles algorithm on a `HousingMarket`. In every round each remaining agent
points to the owner of its favorite house among the original houses of the remaining agents
(possibly itself). The pointing map sends a finite set into itself, so following the pointers
always leads into a cycle; the agents on cycles are the periodic points of the map. Every agent
on a cycle receives the house of the agent it points to and leaves, and the next round starts
with the agents that are left. Each round in which agents remain removes at least one of them,
so no agent is left after `Nat.card A` rounds, and the trades form a permutation of the agents:
the resulting assignment is a bijection from agents to houses.

## Main definitions

* `topOwner M R i`: the owner of agent `i`'s favorite house among the houses of the agents in `R`.
* `topCycleAgents M R`: the agents of `R` on a cycle of `topOwner M R`.
* `ttcRemaining M k`: the agents still present after `k` rounds.
* `ttcRound M i`: the round in which agent `i` leaves; `ttcRounds M`: the number of rounds.
* `ttcTrade M i`: the agent whose house `i` receives; `ttcAssign M i`: that house;
  `ttcAllocation M`: the assignment as a bijection `A ≃ H`.

## Main statements

* `ttcRemaining_natCard`, `ttcRounds_le`: the algorithm stops within `Nat.card A` rounds.
* `ttcTrade_bijective`, `ttcAssign_bijective`, `ttcAllocation_apply`: its outcome is a
  permutation.
* `bijOn_topOwner_topCycleAgents`, `ttcAssign_best`: trades take place along cycles, and every
  agent receives its favorite house among those still present in its round.

## References

* L. Shapley and H. Scarf, *On Cores and Indivisibility*, J. Math. Econ. 1 (1974), 23–37, §6
  (top trading cycles, attributed to David Gale).
* F. Brandt, V. Conitzer, U. Endriss, J. Lang and A. D. Procaccia (eds.), *Handbook of
  Computational Social Choice*, Cambridge University Press, 2016, §14.3.2, pp. 348–349 (the TTC
  algorithm, steps (1) and (l), and Example 14.13).
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.HousingMarket

open Function

variable {A H : Type*} [Finite A] [Nonempty A] (M : HousingMarket A H)

open Classical in
/-- **Top owner.** Agent `i` points to the agent `j ∈ R` whose original house `i` strictly
prefers to the original house of every other agent of `R`. If there is no such agent, which
happens only for empty `R`, agent `i` points to itself. -/
noncomputable def topOwner (R : Set A) (i : A) : A :=
  if h : ∃ j ∈ R, ∀ k ∈ R, k ≠ j → (M.pref i).lt (M.endowment j) (M.endowment k) then
    Classical.choose h
  else i

/-- **Agents on top trading cycles.** The agents of `R` that are periodic points of
`topOwner M R`: following the pointers from such an agent returns to it. -/
noncomputable def topCycleAgents (R : Set A) : Set A :=
  R ∩ periodicPts (M.topOwner R)

/-- **Remaining agents.** The agents still present after `k` rounds: each round removes the
agents on top trading cycles. -/
noncomputable def ttcRemaining (k : ℕ) : Set A :=
  (fun R => R \ M.topCycleAgents R)^[k] Set.univ

/-- **Round of an agent.** The round, counted from `0`, in which agent `i` leaves: the least `k`
such that `i` is not among the agents remaining after `k + 1` rounds. -/
noncomputable def ttcRound (i : A) : ℕ :=
  sInf {k | i ∉ M.ttcRemaining (k + 1)}

/-- **Number of rounds.** The least `k` such that no agent remains after `k` rounds. -/
noncomputable def ttcRounds : ℕ :=
  sInf {k | M.ttcRemaining k = ∅}

/-- **Trade.** The agent whose original house agent `i` receives: the agent `i` points to in its
round. -/
noncomputable def ttcTrade (i : A) : A :=
  M.topOwner (M.ttcRemaining (M.ttcRound i)) i

/-- **Assignment.** The house agent `i` receives. -/
noncomputable def ttcAssign (i : A) : H :=
  M.endowment (M.ttcTrade i)

open Classical in
/-- **TTC allocation.** The assignment as a bijection from agents to houses. It is the
assignment by `ttcAssign_bijective`, so the fallback to the endowment never applies. -/
noncomputable def ttcAllocation : A ≃ H :=
  if h : Bijective M.ttcAssign then Equiv.ofBijective _ h else M.endowment

/-- Every agent has a favorite house among the original houses of a nonempty set of agents. -/
private theorem exists_best {A H : Type*} [Finite A] [Nonempty A] (M : HousingMarket A H)
    (i : A) {R : Set A} (hR : R.Nonempty) :
    ∃ j ∈ R, ∀ k ∈ R, k ≠ j → (M.pref i).lt (M.endowment j) (M.endowment k) := by
  have : DecidableEq A := fun a b => Classical.propDecidable _
  have : Fintype ↥R := (Set.finite_univ.subset (Set.subset_univ R)).fintype
  have key : ∀ s : Finset A, s.Nonempty →
      ∃ j ∈ (s : Set A), ∀ k ∈ (s : Set A),
        k ≠ j → (M.pref i).lt (M.endowment j) (M.endowment k) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro h
      simp at h
    | insert a s ha ih =>
      intro _
      by_cases hs : s.Nonempty
      · obtain ⟨j, hj, hbest⟩ := ih hs
        have hj' : j ∈ s := Finset.mem_coe.mp hj
        by_cases heq : M.endowment a = M.endowment j
        · have haj : a = j := M.endowment.injective heq
          subst haj
          exact absurd hj' ha
        · rcases (M.pref i).total heq with hlt | hlt
          · refine ⟨a, Finset.mem_coe.mpr (Finset.mem_insert_self a s),
              fun k hk hka => ?_⟩
            rw [Finset.mem_coe, Finset.mem_insert] at hk
            rcases hk with rfl | hks
            · exact absurd rfl hka
            · have hks' : k ∈ (s : Set A) := Finset.mem_coe.mpr hks
              by_cases hkj : k = j
              · subst hkj
                exact hlt
              · exact (M.pref i).trans hlt (hbest k hks' hkj)
          · refine ⟨j, Finset.mem_coe.mpr (Finset.mem_insert_of_mem hj'),
              fun k hk hkj => ?_⟩
            rw [Finset.mem_coe, Finset.mem_insert] at hk
            rcases hk with rfl | hks
            · exact hlt
            · exact hbest k (Finset.mem_coe.mpr hks) hkj
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        subst hs
        refine ⟨a, Finset.mem_coe.mpr (Finset.mem_insert_self a ∅),
          fun k hk hka => ?_⟩
        rw [Finset.mem_coe, Finset.mem_insert] at hk
        simp only [Finset.notMem_empty, or_false] at hk
        subst hk
        exact absurd rfl hka
  obtain ⟨x, hx⟩ := hR
  have hne : R.toFinset.Nonempty := ⟨x, Set.mem_toFinset.mpr hx⟩
  obtain ⟨j, hj, hbest⟩ := key R.toFinset hne
  exact ⟨j, Set.mem_toFinset.mp hj, fun k hk hkj => hbest k (Set.mem_toFinset.mpr hk) hkj⟩

/-- If `R` is nonempty, every agent points to an agent of `R`. -/
theorem topOwner_mem {R : Set A} (hR : R.Nonempty) (i : A) : M.topOwner R i ∈ R := by
  have hex : ∃ j ∈ R, ∀ k ∈ R, k ≠ j → (M.pref i).lt (M.endowment j) (M.endowment k) :=
    M.exists_best i hR
  have hchoose : M.topOwner R i = Classical.choose hex := by
    unfold topOwner
    rw [dite_eq_left hex]
  rw [hchoose]
  obtain ⟨hmem, -⟩ := Classical.choose_spec hex
  exact hmem

/-- Agent `i` strictly prefers the house of its top owner in `R` to the house of every other
agent of `R`. -/
theorem topOwner_best {R : Set A} (i : A) {j : A} (hj : j ∈ R) (hne : j ≠ M.topOwner R i) :
    (M.pref i).lt (M.endowment (M.topOwner R i)) (M.endowment j) := by
  have hex : ∃ j ∈ R, ∀ k ∈ R, k ≠ j → (M.pref i).lt (M.endowment j) (M.endowment k) :=
    M.exists_best i ⟨j, hj⟩
  have hchoose : M.topOwner R i = Classical.choose hex := by
    unfold topOwner
    rw [dite_eq_left hex]
  rw [hchoose]
  obtain ⟨-, hbest⟩ := Classical.choose_spec hex
  exact hbest j hj (fun heq => hne (heq.trans hchoose.symm))

/-- The top owner is the agent of `R` whose house agent `i` prefers to every other house of
`R`. -/
theorem topOwner_eq {R : Set A} (i : A) {j : A} (hj : j ∈ R)
    (h : ∀ k ∈ R, k ≠ j → (M.pref i).lt (M.endowment j) (M.endowment k)) :
    M.topOwner R i = j := by
  have hex : ∃ j ∈ R, ∀ k ∈ R, k ≠ j → (M.pref i).lt (M.endowment j) (M.endowment k) :=
    ⟨j, hj, h⟩
  have hchoose : M.topOwner R i = Classical.choose hex := by
    unfold topOwner
    rw [dite_eq_left hex]
  rw [hchoose]
  by_contra hne
  obtain ⟨hmem, hbest⟩ := Classical.choose_spec hex
  have h1 : (M.pref i).lt (M.endowment (Classical.choose hex)) (M.endowment j) :=
    hbest j hj (fun heq => hne heq.symm)
  have h2 : (M.pref i).lt (M.endowment j) (M.endowment (Classical.choose hex)) :=
    h _ hmem hne
  exact (M.pref i).irrefl _ ((M.pref i).trans h1 h2)

/-- Iterates of the pointing map stay inside a nonempty set of agents. -/
private theorem mapsTo_iterate_topOwner {A H : Type*} [Finite A] [Nonempty A]
    (M : HousingMarket A H) {R : Set A} (hR : R.Nonempty) {i : A} (hi : i ∈ R) (m : ℕ) :
    (M.topOwner R)^[m] i ∈ R := by
  induction m with
  | zero => simpa using hi
  | succ m _ => rw [iterate_succ_apply']; exact M.topOwner_mem hR _

/-- Membership in `topCycleAgents` unfolds to presence plus periodicity. -/
private theorem mem_topCycleAgents_iff {A H : Type*} [Finite A] [Nonempty A]
    (M : HousingMarket A H) {R : Set A} {j : A} :
    j ∈ M.topCycleAgents R ↔ j ∈ R ∧ j ∈ periodicPts (M.topOwner R) := by
  simp only [topCycleAgents, Set.mem_inter_iff]

/-- Every nonempty set of agents contains an agent on a top trading cycle. -/
theorem topCycleAgents_nonempty {R : Set A} (hR : R.Nonempty) :
    (M.topCycleAgents R).Nonempty := by
  obtain ⟨i, hi⟩ := hR
  have hR : R.Nonempty := ⟨i, hi⟩
  have : Fintype ↥R := (Set.finite_univ.subset (Set.subset_univ R)).fintype
  have hcard : R.toFinset.card < (Finset.range (R.toFinset.card + 1)).card := by
    rw [Finset.card_range]
    exact Nat.lt_succ_self _
  have hmaps : Set.MapsTo (fun m => (M.topOwner R)^[m] i)
      ↑(Finset.range (R.toFinset.card + 1)) ↑R.toFinset := by
    intro m _
    change (M.topOwner R)^[m] i ∈ ↑R.toFinset
    exact Set.mem_toFinset.mpr (M.mapsTo_iterate_topOwner hR hi m)
  obtain ⟨x, -, y, -, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have heq' : (M.topOwner R)^[x] i = (M.topOwner R)^[y] i := heq
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hper : (M.topOwner R)^[y - x] ((M.topOwner R)^[x] i) = (M.topOwner R)^[x] i := by
      rw [← iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt), heq']
    exact ⟨(M.topOwner R)^[x] i, M.mem_topCycleAgents_iff.mpr
      ⟨M.mapsTo_iterate_topOwner hR hi x, mk_mem_periodicPts (Nat.sub_pos_of_lt hlt) hper⟩⟩
  · have hper : (M.topOwner R)^[x - y] ((M.topOwner R)^[y] i) = (M.topOwner R)^[y] i := by
      rw [← iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt), heq']
    exact ⟨(M.topOwner R)^[y] i, M.mem_topCycleAgents_iff.mpr
      ⟨M.mapsTo_iterate_topOwner hR hi y, mk_mem_periodicPts (Nat.sub_pos_of_lt hlt) hper⟩⟩

/-- The pointers permute the agents on top trading cycles: trades take place along cycles. -/
theorem bijOn_topOwner_topCycleAgents (R : Set A) :
    Set.BijOn (M.topOwner R) (M.topCycleAgents R) (M.topCycleAgents R) := by
  by_cases hR : R.Nonempty
  · refine Set.BijOn.mk (fun x hx => ?_) (fun x hx y hy hxy => ?_) (fun y hy => ?_)
    · obtain ⟨-, hxP⟩ := M.mem_topCycleAgents_iff.mp hx
      refine M.mem_topCycleAgents_iff.mpr ⟨M.topOwner_mem hR x, ?_⟩
      rw [mem_periodicPts] at hxP ⊢
      obtain ⟨n, hn, hper⟩ := hxP
      exact ⟨n, hn, hper.apply⟩
    · obtain ⟨-, hxP⟩ := M.mem_topCycleAgents_iff.mp hx
      obtain ⟨-, hyP⟩ := M.mem_topCycleAgents_iff.mp hy
      rw [mem_periodicPts] at hxP hyP
      obtain ⟨m, hm, hxm⟩ := hxP
      obtain ⟨n, hn, hyn⟩ := hyP
      exact hxm.eq_of_apply_eq hyn hm hn hxy
    · obtain ⟨hyR, hyP⟩ := M.mem_topCycleAgents_iff.mp hy
      rw [mem_periodicPts] at hyP
      obtain ⟨n, hn, hper⟩ := hyP
      refine ⟨(M.topOwner R)^[n.pred] y, M.mem_topCycleAgents_iff.mpr
        ⟨M.mapsTo_iterate_topOwner hR hyR _, mk_mem_periodicPts hn (hper.apply_iterate _)⟩,
        ?_⟩
      rw [← comp_apply (f := M.topOwner R), comp_iterate_pred_of_pos _ hn]
      exact hper
  · have hRe : R = ∅ := Set.not_nonempty_iff_eq_empty.mp hR
    subst hRe
    rw [show M.topCycleAgents ∅ = ∅ from Set.empty_inter _]
    exact Set.bijOn_empty _

/-- One round removes exactly the agents on top trading cycles. -/
theorem ttcRemaining_succ (k : ℕ) :
    M.ttcRemaining (k + 1) = M.ttcRemaining k \ M.topCycleAgents (M.ttcRemaining k) := by
  unfold ttcRemaining
  rw [iterate_succ_apply']

/-- Each round in which agents remain removes at least one of them. -/
theorem ttcRemaining_succ_ssubset {k : ℕ} (hk : (M.ttcRemaining k).Nonempty) :
    M.ttcRemaining (k + 1) ⊂ M.ttcRemaining k := by
  rw [M.ttcRemaining_succ k]
  obtain ⟨x, hx⟩ := M.topCycleAgents_nonempty hk
  obtain ⟨hxR, -⟩ := M.mem_topCycleAgents_iff.mp hx
  refine Set.ssubset_iff_subset_ne.mpr ⟨Set.sdiff_subset, ?_⟩
  intro hcon
  have hmem : x ∈ M.ttcRemaining k \ M.topCycleAgents (M.ttcRemaining k) := by
    rw [hcon]
    exact hxR
  exact ((Set.mem_sdiff x).mp hmem).2 hx

/-- A set of agents has `Nat.card` zero iff it is empty. -/
private theorem natCard_eq_zero_iff {A : Type*} [Finite A] (R : Set A) :
    Nat.card R = 0 ↔ R = ∅ := by
  have hfin : R.Finite := Set.finite_univ.subset (Set.subset_univ R)
  constructor
  · intro h0
    by_contra hne
    have hpos := (Set.natCard_pos hfin).mpr (Set.nonempty_iff_ne_empty.mpr hne)
    omega
  · intro he
    subst he
    by_contra hne0
    have hpos : 0 < Nat.card ↥(∅ : Set A) := Nat.pos_of_ne_zero hne0
    exact Set.not_nonempty_empty ((Set.natCard_pos hfin).mp hpos)

/-- The number of remaining agents strictly drops in every round in which agents remain. -/
private theorem natCard_ttcRemaining_succ_lt {A H : Type*} [Finite A] [Nonempty A]
    (M : HousingMarket A H) {k : ℕ} (hk : (M.ttcRemaining k).Nonempty) :
    Nat.card (M.ttcRemaining (k + 1)) < Nat.card (M.ttcRemaining k) := by
  have hss := M.ttcRemaining_succ_ssubset hk
  have hsub' : M.ttcRemaining (k + 1) ⊆ M.ttcRemaining k :=
    (Set.ssubset_iff_subset_ne.mp hss).1
  have : Fintype ↥(M.ttcRemaining k) :=
    (Set.finite_univ.subset (Set.subset_univ _)).fintype
  have : Fintype ↥(M.ttcRemaining (k + 1)) :=
    (Set.finite_univ.subset (Set.subset_univ _)).fintype
  have hsub : (M.ttcRemaining (k + 1)).toFinset ⊆ (M.ttcRemaining k).toFinset := by
    intro x hx
    exact Set.mem_toFinset.mpr (hsub' (Set.mem_toFinset.mp hx))
  obtain ⟨x, hxt, hxs⟩ := Set.exists_of_ssubset hss
  have hmem : x ∈ (M.ttcRemaining k).toFinset := Set.mem_toFinset.mpr hxt
  have hnot : x ∉ (M.ttcRemaining (k + 1)).toFinset := fun h => hxs (Set.mem_toFinset.mp h)
  have hne : (M.ttcRemaining (k + 1)).toFinset ≠ (M.ttcRemaining k).toFinset := by
    intro hcon
    rw [hcon] at hnot
    exact hnot hmem
  have hss' : (M.ttcRemaining (k + 1)).toFinset ⊂ (M.ttcRemaining k).toFinset :=
    ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
  have hcard := Finset.card_lt_card hss'
  have e1 : Nat.card (M.ttcRemaining (k + 1)) = (M.ttcRemaining (k + 1)).toFinset.card := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
  have e2 : Nat.card (M.ttcRemaining k) = (M.ttcRemaining k).toFinset.card := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
  rw [e1, e2]
  exact hcard

/-- **Termination.** No agent remains after `Nat.card A` rounds. -/
theorem ttcRemaining_natCard : M.ttcRemaining (Nat.card A) = ∅ := by
  have hle : ∀ k : ℕ, Nat.card (M.ttcRemaining k) ≤ Nat.card A - k := by
    intro k
    induction k with
    | zero =>
      have h0 : M.ttcRemaining 0 = Set.univ := rfl
      rw [h0, Nat.card_univ, Nat.sub_zero]
    | succ k ih =>
      show Nat.card (M.ttcRemaining (k + 1)) ≤ Nat.card A - (k + 1)
      by_cases hk : (M.ttcRemaining k).Nonempty
      · have hlt := M.natCard_ttcRemaining_succ_lt hk
        omega
      · have he : M.ttcRemaining (k + 1) = ∅ := by
          have hek : M.ttcRemaining k = ∅ := Set.not_nonempty_iff_eq_empty.mp hk
          rw [M.ttcRemaining_succ k, hek, Set.empty_sdiff]
        have h0 : Nat.card (M.ttcRemaining (k + 1)) = 0 := (natCard_eq_zero_iff _).mpr he
        omega
  have hN := hle (Nat.card A)
  rw [Nat.sub_self] at hN
  have h0 : Nat.card (M.ttcRemaining (Nat.card A)) = 0 := by omega
  exact (natCard_eq_zero_iff _).mp h0

/-- No agent remains after `ttcRounds M` rounds. -/
theorem ttcRemaining_ttcRounds : M.ttcRemaining M.ttcRounds = ∅ := by
  have hne : {k | M.ttcRemaining k = ∅}.Nonempty := ⟨Nat.card A, M.ttcRemaining_natCard⟩
  exact Nat.sInf_mem hne

/-- Agents remain after every number of rounds below `ttcRounds M`. -/
theorem ttcRemaining_nonempty_of_lt_ttcRounds {k : ℕ} (hk : k < M.ttcRounds) :
    (M.ttcRemaining k).Nonempty := by
  by_contra hcon
  have he : M.ttcRemaining k = ∅ := Set.not_nonempty_iff_eq_empty.mp hcon
  have hle : M.ttcRounds ≤ k := Nat.sInf_le he
  omega

/-- **The algorithm takes at most `Nat.card A` rounds.** -/
theorem ttcRounds_le : M.ttcRounds ≤ Nat.card A := by
  exact Nat.sInf_le M.ttcRemaining_natCard

/-- Remaining agents shrink (weakly) every round. -/
private theorem ttcRemaining_subset_succ {A H : Type*} [Finite A] [Nonempty A]
    (M : HousingMarket A H) (k : ℕ) :
    M.ttcRemaining (k + 1) ⊆ M.ttcRemaining k := by
  rw [M.ttcRemaining_succ k]
  exact Set.sdiff_subset

/-- Remaining agents are antitone in the round number. -/
private theorem ttcRemaining_antitone {A H : Type*} [Finite A] [Nonempty A]
    (M : HousingMarket A H) : Antitone M.ttcRemaining :=
  antitone_nat_of_succ_le (fun k => M.ttcRemaining_subset_succ k)

/-- Every agent leaves eventually: the set defining its round is nonempty. -/
private theorem ttcRound_set_nonempty {A H : Type*} [Finite A] [Nonempty A]
    (M : HousingMarket A H) (j : A) : {m | j ∉ M.ttcRemaining (m + 1)}.Nonempty := by
  refine ⟨M.ttcRounds, ?_⟩
  change j ∉ M.ttcRemaining (M.ttcRounds + 1)
  have hle : M.ttcRounds ≤ M.ttcRounds + 1 := by omega
  have hsub := M.ttcRemaining_antitone hle
  rw [M.ttcRemaining_ttcRounds] at hsub
  intro hj
  exact (Set.mem_empty_iff_false j).mp (hsub hj)

/-- An agent on a top trading cycle in round `k` leaves exactly in round `k`. -/
private theorem ttcRound_of_mem_topCycleAgents {A H : Type*} [Finite A] [Nonempty A]
    (M : HousingMarket A H) {k : ℕ} {j : A}
    (hj : j ∈ M.topCycleAgents (M.ttcRemaining k)) : M.ttcRound j = k := by
  obtain ⟨hjR, -⟩ := M.mem_topCycleAgents_iff.mp hj
  have hmemk : k ∈ {m | j ∉ M.ttcRemaining (m + 1)} := by
    change j ∉ M.ttcRemaining (k + 1)
    rw [M.ttcRemaining_succ k]
    intro hcon
    exact ((Set.mem_sdiff j).mp hcon).2 hj
  have hle : M.ttcRound j ≤ k := Nat.sInf_le hmemk
  have hge : k ≤ M.ttcRound j := by
    by_contra hcon
    have hnot : j ∉ M.ttcRemaining (M.ttcRound j + 1) :=
      Nat.sInf_mem (M.ttcRound_set_nonempty j)
    have hsub := M.ttcRemaining_antitone (show M.ttcRound j + 1 ≤ k by omega)
    exact hnot (hsub hjR)
  omega

/-- In its round, agent `i` is present and on a top trading cycle. -/
theorem mem_topCycleAgents_ttcRound (i : A) :
    i ∈ M.topCycleAgents (M.ttcRemaining (M.ttcRound i)) := by
  have hnot : i ∉ M.ttcRemaining (M.ttcRound i + 1) :=
    Nat.sInf_mem (M.ttcRound_set_nonempty i)
  have hmem : i ∈ M.ttcRemaining (M.ttcRound i) := by
    by_contra hcon
    by_cases h0 : M.ttcRound i = 0
    · rw [h0] at hcon
      have h0' : M.ttcRemaining 0 = Set.univ := rfl
      rw [h0'] at hcon
      exact hcon (Set.mem_univ i)
    · have hpos : 0 < M.ttcRound i := Nat.pos_of_ne_zero h0
      have hmem' : M.ttcRound i - 1 ∈ {m | i ∉ M.ttcRemaining (m + 1)} := by
        change i ∉ M.ttcRemaining (M.ttcRound i - 1 + 1)
        rw [Nat.sub_add_cancel hpos]
        exact hcon
      have hle : M.ttcRound i ≤ M.ttcRound i - 1 := Nat.sInf_le hmem'
      omega
  by_contra hC
  apply hnot
  rw [M.ttcRemaining_succ]
  exact (Set.mem_sdiff i).mpr ⟨hmem, hC⟩

/-- Every agent leaves in one of the `ttcRounds M` rounds. -/
theorem ttcRound_lt_ttcRounds (i : A) : M.ttcRound i < M.ttcRounds := by
  have hmem := M.mem_topCycleAgents_ttcRound i
  obtain ⟨hiR, -⟩ := M.mem_topCycleAgents_iff.mp hmem
  by_contra hcon
  have hle : M.ttcRounds ≤ M.ttcRound i := not_lt.mp hcon
  have hsub := M.ttcRemaining_antitone hle
  rw [M.ttcRemaining_ttcRounds] at hsub
  exact (Set.mem_empty_iff_false i).mp (hsub hiR)

/-- An agent and the agent whose house it receives leave in the same round. -/
theorem ttcRound_ttcTrade (i : A) : M.ttcRound (M.ttcTrade i) = M.ttcRound i := by
  have hi := M.mem_topCycleAgents_ttcRound i
  have hmaps := (M.bijOn_topOwner_topCycleAgents (M.ttcRemaining (M.ttcRound i))).mapsTo
  have hmem : M.ttcTrade i ∈ M.topCycleAgents (M.ttcRemaining (M.ttcRound i)) := hmaps hi
  exact M.ttcRound_of_mem_topCycleAgents hmem

/-- Every agent receives its favorite house among the houses of the agents present in its
round. -/
theorem ttcAssign_best (i : A) {j : A} (hj : j ∈ M.ttcRemaining (M.ttcRound i))
    (hne : j ≠ M.ttcTrade i) : (M.pref i).lt (M.ttcAssign i) (M.endowment j) := by
  exact M.topOwner_best i hj
    (show j ≠ M.topOwner (M.ttcRemaining (M.ttcRound i)) i from hne)

/-- **The trades form a permutation of the agents.** -/
theorem ttcTrade_bijective : Bijective M.ttcTrade := by
  constructor
  · intro i j hij
    have hr : M.ttcRound i = M.ttcRound j := by
      have hri := M.ttcRound_ttcTrade i
      have hrj := M.ttcRound_ttcTrade j
      rw [← hri, ← hrj, hij]
    have hi := M.mem_topCycleAgents_ttcRound i
    have hj := M.mem_topCycleAgents_ttcRound j
    rw [← hr] at hj
    have hinj := (M.bijOn_topOwner_topCycleAgents (M.ttcRemaining (M.ttcRound i))).injOn
    apply hinj hi hj
    change M.ttcTrade i = M.topOwner (M.ttcRemaining (M.ttcRound i)) j
    rw [hij]
    change M.topOwner (M.ttcRemaining (M.ttcRound j)) j = _
    rw [hr]
  · intro j
    have hj := M.mem_topCycleAgents_ttcRound j
    have hsurj := (M.bijOn_topOwner_topCycleAgents (M.ttcRemaining (M.ttcRound j))).surjOn
    obtain ⟨x, hxC, hxy⟩ := hsurj hj
    have hrx : M.ttcRound x = M.ttcRound j := M.ttcRound_of_mem_topCycleAgents hxC
    refine ⟨x, ?_⟩
    change M.topOwner (M.ttcRemaining (M.ttcRound x)) x = j
    rw [hrx]
    exact hxy

/-- **The TTC assignment is a bijection from agents to houses.** -/
theorem ttcAssign_bijective : Bijective M.ttcAssign := by
  exact M.endowment.bijective.comp M.ttcTrade_bijective

/-- The TTC allocation assigns every agent its TTC house. -/
theorem ttcAllocation_apply (i : A) : M.ttcAllocation i = M.ttcAssign i := by
  unfold ttcAllocation
  rw [dite_eq_left M.ttcAssign_bijective, Equiv.ofBijective_apply]

end MathlibExt.GameTheory.Matching.HousingMarket
