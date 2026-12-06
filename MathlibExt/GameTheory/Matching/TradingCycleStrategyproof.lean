/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.TopTradingCycles
import Mathlib.Tactic

/-!
# Strategy-proofness of top trading cycles

For a Shapley–Scarf housing market with strict preferences, fix the endowment and the reports of
every agent except `i`. Whatever strict order `i` reports, the house `i` receives from the Atlas
`ttcAllocation` is never strictly better, under `i`'s true preferences, than the house `i`
receives by reporting truthfully. No restriction is placed on the reports (full domain of strict
total orders).

The proof follows Roth, *Incentive compatibility in a market with indivisible goods*, Economics
Letters 9 (1982), §§3–4: the rounds before `i` leaves do not depend on `i`'s report as long as
`i` has not yet left, and an agent never leaves before the owner it points to.

* If `i` leaves no earlier under the report than under truth, both runs have the same remaining
  agents up to `i`'s true round, so the house `i` gets under the report was still available when
  `i` chose its favorite house truthfully.
* If `i` leaves strictly earlier under the report, both runs have the same remaining agents up to
  that round. The reported cycle through `i` is a chain of true pointers from the owner of `i`'s
  new house back to `i`, so that owner leaves no earlier than `i` in the true run.

## Main statements

* `ttcAllocation_strategyproof`: for any market `N` that differs from `M` only in agent `i`'s
  preferences, `i` does not strictly prefer `N.ttcAllocation i` to `M.ttcAllocation i`.
* `ttcAllocation_strategyproof_update`: the same with the report written as `Function.update`.
* `ttcAllocation_eq_or_lt_of_misreport`: the truthful house is the same or strictly better.
-/

public section

namespace MathlibExt.GameTheory.Matching.HousingMarket

open Function MathlibExt.Order

variable {A H : Type*} [Finite A] [Nonempty A]

section Rounds

variable (M : HousingMarket A H)

theorem mem_topCycleAgents_iff' {R : Set A} {x : A} :
    x ∈ M.topCycleAgents R ↔ x ∈ R ∧ x ∈ periodicPts (M.topOwner R) :=
  Iff.rfl

/-- The remaining agents shrink from round to round. -/
theorem ttcRemaining_anti : Antitone M.ttcRemaining :=
  antitone_nat_of_succ_le fun t => by
    rw [M.ttcRemaining_succ]
    exact Set.sdiff_subset

/-- An agent is gone after its round. -/
theorem notMem_ttcRemaining_ttcRound_succ (i : A) :
    i ∉ M.ttcRemaining (M.ttcRound i + 1) := by
  rw [M.ttcRemaining_succ]
  exact fun h => ((Set.mem_sdiff i).mp h).2 (M.mem_topCycleAgents_ttcRound i)

/-- An agent is present in every round up to its own. -/
theorem mem_ttcRemaining_of_le_ttcRound {i : A} {t : ℕ} (h : t ≤ M.ttcRound i) :
    i ∈ M.ttcRemaining t :=
  M.ttcRemaining_anti h ((M.mem_topCycleAgents_iff').mp (M.mem_topCycleAgents_ttcRound i)).1

/-- An agent present in round `t` leaves in round `t` or later. -/
theorem le_ttcRound_of_mem_ttcRemaining {i : A} {t : ℕ} (h : i ∈ M.ttcRemaining t) :
    t ≤ M.ttcRound i := by
  by_contra hlt
  exact M.notMem_ttcRemaining_ttcRound_succ i
    (M.ttcRemaining_anti (show M.ttcRound i + 1 ≤ t by omega) h)

/-- An agent on a top trading cycle of round `t` leaves in round `t`. -/
theorem ttcRound_eq_of_mem_topCycleAgents {i : A} {t : ℕ}
    (h : i ∈ M.topCycleAgents (M.ttcRemaining t)) : M.ttcRound i = t := by
  have hmem : t ∈ {k | i ∉ M.ttcRemaining (k + 1)} := by
    change i ∉ M.ttcRemaining (t + 1)
    rw [M.ttcRemaining_succ]
    exact fun h' => ((Set.mem_sdiff i).mp h').2 h
  have hle : M.ttcRound i ≤ t := Nat.sInf_le hmem
  have hge : t ≤ M.ttcRound i :=
    M.le_ttcRound_of_mem_ttcRemaining ((M.mem_topCycleAgents_iff').mp h).1
  omega

/-- An agent on a top trading cycle of round `t` trades with the owner it points to then. -/
theorem ttcTrade_eq_of_mem_topCycleAgents {i : A} {t : ℕ}
    (h : i ∈ M.topCycleAgents (M.ttcRemaining t)) :
    M.ttcTrade i = M.topOwner (M.ttcRemaining t) i := by
  unfold ttcTrade
  rw [M.ttcRound_eq_of_mem_topCycleAgents h]

/-- **An agent never leaves before the owner it points to.** If `x` is present in round `s` and
points to `y` then, `y` leaves no later than `x`: while `y` stays, `x` keeps pointing to `y`. -/
theorem ttcRound_topOwner_le {x : A} {s : ℕ} (hx : x ∈ M.ttcRemaining s) :
    M.ttcRound (M.topOwner (M.ttcRemaining s) x) ≤ M.ttcRound x := by
  by_contra hlt
  have hsr : s ≤ M.ttcRound x := M.le_ttcRound_of_mem_ttcRemaining hx
  have hyr : M.topOwner (M.ttcRemaining s) x ∈ M.ttcRemaining (M.ttcRound x) :=
    M.mem_ttcRemaining_of_le_ttcRound (by omega)
  have hsub : M.ttcRemaining (M.ttcRound x) ⊆ M.ttcRemaining s := M.ttcRemaining_anti hsr
  have htrade : M.ttcTrade x = M.topOwner (M.ttcRemaining s) x := by
    unfold ttcTrade
    exact M.topOwner_eq x hyr (fun k hk hne => M.topOwner_best x (hsub hk) hne)
  have hround := M.ttcRound_ttcTrade x
  rw [htrade] at hround
  omega

/-- **Individual rationality.** No agent strictly prefers its own house to its TTC house. -/
theorem ttcAllocation_not_lt_endowment (i : A) :
    ¬ (M.pref i).lt (M.endowment i) (M.ttcAllocation i) := by
  rw [M.ttcAllocation_apply]
  intro h
  change (M.pref i).lt (M.endowment i) (M.endowment (M.ttcTrade i)) at h
  by_cases he : i = M.ttcTrade i
  · rw [← he] at h
    exact (M.pref i).irrefl _ h
  · have hbest := (M.ttcAssign_best i (M.mem_ttcRemaining_of_le_ttcRound le_rfl) he).1
    exact (M.pref i).irrefl _ ((M.pref i).trans h hbest)

end Rounds

/-! ## Pointing maps that differ at one agent -/

/-- Iterates of two maps agree along an orbit of `f` that avoids the only point where they may
differ. -/
theorem iterate_eq_of_forall_ne {α : Type*} {f g : α → α} {i x : α}
    (hfg : ∀ y, y ≠ i → g y = f y) (hx : ∀ n, f^[n] x ≠ i) (n : ℕ) :
    g^[n] x = f^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ih, hfg _ (hx n)]

/-- If `f` and `g` agree away from `i` and `i` is not periodic for `f`, every periodic point of
`f` is periodic for `g`: its cycle avoids `i`. -/
theorem mem_periodicPts_of_agree {α : Type*} {f g : α → α} {i x : α}
    (hfg : ∀ y, y ≠ i → g y = f y) (hi : i ∉ periodicPts f) (hx : x ∈ periodicPts f) :
    x ∈ periodicPts g := by
  obtain ⟨n, hn, hper⟩ := mem_periodicPts.mp hx
  have hne : ∀ m, f^[m] x ≠ i := by
    intro m hm
    apply hi
    rw [← hm]
    exact mk_mem_periodicPts hn (hper.apply_iterate m)
  have hfx : f^[n] x = x := hper
  have hgx : g^[n] x = x := (iterate_eq_of_forall_ne hfg hne n).trans hfx
  exact mk_mem_periodicPts hn hgx

/-- Suppose `i` has positive period for `g`, `g i ∈ R`, and `g y = f y` for all `y ∈ R` with
`y ≠ i`. If `f` maps `R` into itself and `ρ (f y) ≤ ρ y` on `R`, then `ρ i ≤ ρ (g i)`. -/
theorem le_apply_of_isPeriodicPt {α : Type*} {f g : α → α} {R : Set α} {ρ : α → ℕ} {i : α}
    (hfg : ∀ y ∈ R, y ≠ i → g y = f y) (hfR : ∀ y ∈ R, f y ∈ R)
    (hρ : ∀ y ∈ R, ρ (f y) ≤ ρ y) (hgR : g i ∈ R) {m : ℕ} (hm : 0 < m)
    (hper : IsPeriodicPt g m i) : ρ i ≤ ρ (g i) := by
  by_contra hlt
  have step : ∀ n, g^[n] (g i) ∈ R ∧ ρ (g^[n] (g i)) < ρ i := by
    intro n
    induction n with
    | zero =>
      change g i ∈ R ∧ ρ (g i) < ρ i
      exact ⟨hgR, by omega⟩
    | succ n ih =>
      obtain ⟨hxR, hxρ⟩ := ih
      have hxi : g^[n] (g i) ≠ i := fun h => by
        rw [h] at hxρ
        exact lt_irrefl _ hxρ
      rw [iterate_succ_apply', hfg _ hxR hxi]
      exact ⟨hfR _ hxR, lt_of_le_of_lt (hρ _ hxR) hxρ⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hback : g^[k] (g i) = i := hper
  have h := (step k).2
  rw [hback] at h
  exact lt_irrefl _ h

section Misreport

/-- Given the same nonempty menu, endowment and report of `x`, its top owner is unchanged. -/
theorem topOwner_congr (M N : HousingMarket A H) (hE : N.endowment = M.endowment) {R : Set A}
    (hR : R.Nonempty) {x : A} (hx : N.pref x = M.pref x) : N.topOwner R x = M.topOwner R x :=
  N.topOwner_eq x (M.topOwner_mem hR x) fun k hk hne => by
    rw [hE, hx]
    exact M.topOwner_best x hk hne

/-- If `i ∈ R`, the two pointing maps agree away from `i`, and `i` lies on no top trading cycle
of `R` in either market, the markets have the same top trading cycle agents in `R`. -/
theorem topCycleAgents_eq_of_agree (M N : HousingMarket A H) {R : Set A} {i : A}
    (hfg : ∀ y, y ≠ i → N.topOwner R y = M.topOwner R y) (hiR : i ∈ R)
    (hM : i ∉ M.topCycleAgents R) (hN : i ∉ N.topCycleAgents R) :
    N.topCycleAgents R = M.topCycleAgents R := by
  have hiM : i ∉ periodicPts (M.topOwner R) := fun h => hM
      ((M.mem_topCycleAgents_iff').mpr ⟨hiR, h⟩)
  have hiN : i ∉ periodicPts (N.topOwner R) := fun h => hN
      ((N.mem_topCycleAgents_iff').mpr ⟨hiR, h⟩)
  ext x
  rw [M.mem_topCycleAgents_iff', N.mem_topCycleAgents_iff']
  constructor
  · rintro ⟨hxR, hx⟩
    exact ⟨hxR, mem_periodicPts_of_agree (fun y hy => (hfg y hy).symm) hiN hx⟩
  · rintro ⟨hxR, hx⟩
    exact ⟨hxR, mem_periodicPts_of_agree hfg hiM hx⟩

/-- **The rounds before agent `i` leaves do not depend on `i`'s report.** If `N` differs from `M`
only in the preferences of `i`, both runs have the same remaining agents in every round `t` up to
the round in which `i` leaves in either run. -/
theorem ttcRemaining_eq_of_le (M N : HousingMarket A H) (i : A)
    (hE : N.endowment = M.endowment) (hP : ∀ x, x ≠ i → N.pref x = M.pref x) :
    ∀ t, t ≤ M.ttcRound i → t ≤ N.ttcRound i → N.ttcRemaining t = M.ttcRemaining t := by
  intro t
  induction t with
  | zero => intro _ _; rfl
  | succ t ih =>
    intro hM hN
    have heq := ih (by omega) (by omega)
    have hiR : i ∈ M.ttcRemaining t := M.mem_ttcRemaining_of_le_ttcRound (by omega)
    have hiM : i ∉ M.topCycleAgents (M.ttcRemaining t) := fun h => by
      have := M.ttcRound_eq_of_mem_topCycleAgents h
      omega
    have hiN : i ∉ N.topCycleAgents (M.ttcRemaining t) := fun h => by
      rw [← heq] at h
      have := N.ttcRound_eq_of_mem_topCycleAgents h
      omega
    have hfg : ∀ y, y ≠ i →
        N.topOwner (M.ttcRemaining t) y = M.topOwner (M.ttcRemaining t) y :=
      fun y hy => topOwner_congr M N hE ⟨i, hiR⟩ (hP y hy)
    rw [M.ttcRemaining_succ, N.ttcRemaining_succ, heq,
      topCycleAgents_eq_of_agree M N hfg hiR hiM hiN]

/-- **Key lemma.** Under any report of agent `i`, the owner of the house `i` receives is still
present in `i`'s true round. -/
theorem ttcTrade_mem_ttcRemaining_of_misreport (M N : HousingMarket A H) (i : A)
    (hE : N.endowment = M.endowment) (hP : ∀ x, x ≠ i → N.pref x = M.pref x) :
    N.ttcTrade i ∈ M.ttcRemaining (M.ttcRound i) := by
  rcases le_or_gt (M.ttcRound i) (N.ttcRound i) with hk | hk
  · -- `i` leaves no earlier under the report.
    have heq := ttcRemaining_eq_of_le M N i hE hP (M.ttcRound i) le_rfl hk
    have hj : N.ttcTrade i ∈ N.ttcRemaining (N.ttcRound i) :=
      ((N.mem_topCycleAgents_iff').mp ((N.bijOn_topOwner_topCycleAgents _).mapsTo
        (N.mem_topCycleAgents_ttcRound i))).1
    rw [← heq]
    exact N.ttcRemaining_anti hk hj
  · -- `i` leaves strictly earlier under the report.
    have heq := ttcRemaining_eq_of_le M N i hE hP (N.ttcRound i) hk.le le_rfl
    have hiC : i ∈ N.topCycleAgents (M.ttcRemaining (N.ttcRound i)) := by
      rw [← heq]
      exact N.mem_topCycleAgents_ttcRound i
    obtain ⟨hiR, hiP⟩ := (N.mem_topCycleAgents_iff').mp hiC
    obtain ⟨m, hm, hper⟩ := mem_periodicPts.mp hiP
    have hR : (M.ttcRemaining (N.ttcRound i)).Nonempty := ⟨i, hiR⟩
    have hle : M.ttcRound i ≤ M.ttcRound (N.topOwner (M.ttcRemaining (N.ttcRound i)) i) :=
      le_apply_of_isPeriodicPt (f := M.topOwner (M.ttcRemaining (N.ttcRound i)))
        (g := N.topOwner (M.ttcRemaining (N.ttcRound i)))
        (R := M.ttcRemaining (N.ttcRound i)) (ρ := M.ttcRound)
        (fun y _ hy => topOwner_congr M N hE hR (hP y hy))
        (fun y _ => M.topOwner_mem hR y) (fun y hy => M.ttcRound_topOwner_le hy)
        (N.topOwner_mem hR i) hm hper
    have hj : N.ttcTrade i = N.topOwner (M.ttcRemaining (N.ttcRound i)) i := by
      unfold ttcTrade
      rw [heq]
    rw [hj]
    exact M.mem_ttcRemaining_of_le_ttcRound hle

/-- **Strategy-proofness of top trading cycles** (Roth 1982, §§3–4). Fix the endowment and the
reports of all agents other than `i`. For any strict report of `i` (the market `N`), `i` does not
strictly prefer, under its true preferences, its TTC house under `N` to its TTC house under
truthful reporting. -/
theorem ttcAllocation_strategyproof (M N : HousingMarket A H) (i : A)
    (hE : N.endowment = M.endowment) (hP : ∀ x, x ≠ i → N.pref x = M.pref x) :
    ¬ (M.pref i).lt (N.ttcAllocation i) (M.ttcAllocation i) := by
  rw [N.ttcAllocation_apply, M.ttcAllocation_apply]
  intro hlt
  have hj := ttcTrade_mem_ttcRemaining_of_misreport M N i hE hP
  change (M.pref i).lt (N.endowment (N.ttcTrade i)) (M.ttcAssign i) at hlt
  rw [hE] at hlt
  by_cases he : N.ttcTrade i = M.ttcTrade i
  · rw [he] at hlt
    exact (M.pref i).irrefl _ hlt
  · exact (M.pref i).irrefl _ ((M.pref i).trans hlt (M.ttcAssign_best i hj he).1)

/-- Strategy-proofness with the report written as an update of the preference profile. -/
theorem ttcAllocation_strategyproof_update [DecidableEq A] (M : HousingMarket A H) (i : A)
    (report : StrictTotalOrder H) :
    ¬ (M.pref i).lt
      ((HousingMarket.mk M.endowment (Function.update M.pref i report)).ttcAllocation i)
      (M.ttcAllocation i) :=
  ttcAllocation_strategyproof M _ i rfl fun x hx => by
    exact Function.update_of_ne hx _ _

/-- Equivalently, the truthful house is the same as or strictly better than any reported one. -/
theorem ttcAllocation_eq_or_lt_of_misreport (M N : HousingMarket A H) (i : A)
    (hE : N.endowment = M.endowment) (hP : ∀ x, x ≠ i → N.pref x = M.pref x) :
    N.ttcAllocation i = M.ttcAllocation i ∨
      (M.pref i).lt (M.ttcAllocation i) (N.ttcAllocation i) := by
  by_cases h : N.ttcAllocation i = M.ttcAllocation i
  · exact Or.inl h
  · exact Or.inr (((M.pref i).total (Ne.symm h)).resolve_right
      (ttcAllocation_strategyproof M N i hE hP))

end Misreport

end MathlibExt.GameTheory.Matching.HousingMarket
