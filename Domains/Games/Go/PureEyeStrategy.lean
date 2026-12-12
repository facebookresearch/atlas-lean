/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Games.Go.SankoTransitions
public import Domains.Games.Go.StaticPassSafety
public import Domains.Games.Go.CertificateBudget

@[expose] public section

/-! A symbolic pure-eye mop-up strategy under actual Sanko rules. It covers all
legal opponent moves and uses exact history/pass safeguards, not a life label. -/
namespace Go.PureEyeFamily
variable {rows cols : Nat}

private theorem other_of_ne {c owner : Color} (different : c ≠ owner) : c = owner.other := by
  cases c <;> cases owner <;> simp_all [Color.other]

private structure Safe (g : Geometry rows cols) (owner : Color) (komi2 : Int)
    (s : State rows cols) : Prop where
  holds : Holds g owner s.board
  valid : s.board.HasLiberties
  protection : s.territoryProtected owner g.territory
  passes : s.phase = .playing → s.consecutivePasses ≤ 1
  passSafe : s.consecutivePasses = 1 ∧ s.toMove ≠ owner → Clear g owner s.board
  phase : s.phase = .playing ∨ ∃ o, s.phase = .finished o ∧ Outcome.ThresholdWin owner komi2 o

private theorem safe_stone {g : Geometry rows cols} {owner : Color} {komi2 : Int}
    {s t : State rows cols} {played : Point rows cols} (safe : Safe g owner komi2 s)
    (playing : s.phase = .playing) (step : s.play? Rules.sanko (.place played) = some t)
    (ownerFill : s.toMove = owner → ∃ room ∈ g.rooms, played ∈ room ∧
      ∃ q ∈ room, s.board q = some owner.other) : Safe g owner komi2 t := by
  have facts := State.sanko_stone_facts step
  have boardFacts : Holds g owner t.board ∧
      (∀ p ∈ g.territory, s.board p = some owner → t.board p = some owner) := by
    by_cases own : s.toMove = owner
    · obtain ⟨room, chosen, inside, intruder⟩ := ownerFill own
      constructor
      · rw [facts.board, own]
        exact holds_after_owner_capture safe.holds safe.valid chosen intruder inside facts.empty
      · intro p _ occupied
        rw [facts.board, own]
        exact Board.placeAndCapture_retains_own facts.empty occupied
    · have other := other_of_ne own
      constructor
      · have liberty := facts.liberty
        rw [facts.board, other] at liberty ⊢
        exact holds_after_opponent_capture safe.holds facts.empty liberty
      · intro p inside occupied
        rw [facts.board, other]
        exact protected_survives_opponent_capture safe.holds (Finset.mem_union_right _ inside)
          occupied facts.empty
  refine ⟨boardFacts.1, State.sanko_step_hasLiberties safe.valid step,
    State.sanko_step_territory_protected playing safe.protection step boardFacts.2, ?_, ?_,
    Or.inl facts.phase⟩
  · intro _
    rw [facts.passes]
    omega
  · rintro ⟨one, _⟩
    rw [facts.passes] at one
    cases one

private theorem safe_pass {g : Geometry rows cols} {owner : Color} {komi2 : Int}
    {s t : State rows cols} (enough : AreaSufficient g owner komi2) (safe : Safe g owner komi2 s)
    (playing : s.phase = .playing) (step : s.play? Rules.sanko .pass = some t)
    (ownerClears : s.toMove = owner → Clear g owner s.board) : Safe g owner komi2 t := by
  have facts := State.sanko_pass_facts playing step
  have retained : ∀ p ∈ g.territory, s.board p = some owner → t.board p = some owner := by
    intro p _ occupied
    rw [facts.board]
    exact occupied
  refine ⟨?_, ?_, State.sanko_step_territory_protected playing safe.protection step retained,
    ?_, ?_, ?_⟩
  · rw [facts.board]
    exact safe.holds
  · rw [facts.board]
    exact safe.valid
  · intro targetPlaying
    have notEnds : ¬2 ≤ s.consecutivePasses + 1 := by
      intro ends
      have phase := facts.phase
      rw [ite_eq_left ends, targetPlaying] at phase
      cases phase
    rw [facts.passes]
    omega
  · rintro ⟨_, opponentNext⟩
    have currentOwner : s.toMove = owner := by
      by_contra different
      have other := other_of_ne different
      have nextOwner : t.toMove = owner := by rw [facts.toMove, other, Color.other_other]
      exact opponentNext nextOwner
    rw [facts.board]
    exact ownerClears currentOwner
  · by_cases ends : 2 ≤ s.consecutivePasses + 1
    · have clear : Clear g owner s.board := by
        by_cases own : s.toMove = owner
        · exact ownerClears own
        · have passes : s.consecutivePasses = 1 := by have bounded := safe.passes playing; omega
          exact safe.passSafe ⟨passes, own⟩
      exact Or.inr ⟨.scored (margin2 Rules.sanko s.board s.prisoners),
        by simpa only [ite_eq_left ends] using facts.phase,
        cleared_score_wins safe.holds clear komi2 enough s.prisoners⟩
    · exact Or.inl (by simpa only [ite_eq_right ends] using facts.phase)

private theorem safe_opponent_resign {g : Geometry rows cols} {owner : Color} {komi2 : Int}
    {s t : State rows cols} (safe : Safe g owner komi2 s) (playing : s.phase = .playing)
    (step : s.play? Rules.sanko .resign = some t) (opponent : s.toMove ≠ owner) :
    Safe g owner komi2 t := by
  rw [State.sanko_resign_target playing step]
  refine ⟨safe.holds, safe.valid, safe.protection, ?_, safe.passSafe, ?_⟩
  · intro impossible
    cases impossible
  · exact Or.inr ⟨.resigned s.toMove, rfl,
      by simpa only [Outcome.ThresholdWin] using other_of_ne opponent⟩

/-- Both colors can realize the protected area guarantee by actual mop-up
and final passes. No enumeration of game states is used in this proof. -/
theorem certificate {g : Geometry rows cols} {owner : Color} {komi2 : Int}
    (enough : AreaSufficient g owner komi2) (s : State rows cols)
    (playing : s.phase = .playing) (holds : Holds g owner s.board)
    (valid : s.board.HasLiberties) (protection : s.territoryProtected owner g.territory)
    (passes : s.consecutivePasses ≤ 1) (continues : s.staticContinuesFor owner) :
    Nonempty ((Rules.sanko.playoutSpec rfl rows cols).Certificate owner
      (Outcome.ThresholdWin owner komi2) s s.terminationRank) := by
  classical
  have general : ∀ n (s : State rows cols), s.terminationRank = n → Safe g owner komi2 s →
      Nonempty ((Rules.sanko.playoutSpec rfl rows cols).Certificate owner
        (Outcome.ThresholdWin owner komi2) s n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro s rank safe
        rcases safe.phase with playing | ⟨o, finished, good⟩
        · have positive := s.terminationRank_pos playing
          cases n with
          | zero => omega
          | succ n =>
              have next {m : Move rows cols} {t : State rows cols}
                  (step : s.play? Rules.sanko m = some t) (targetSafe : Safe g owner komi2 t) :
                  Nonempty ((Rules.sanko.playoutSpec rfl rows cols).Certificate owner
                    (Outcome.ThresholdWin owner komi2) t n) := by
                have progress := State.sanko_step_rank_lt step
                obtain ⟨cert⟩ := ih t.terminationRank (by omega) t rfl targetSafe
                exact ⟨cert.weaken (by omega)⟩
              have passStep : s.play? Rules.sanko .pass =
                  some (s.advance Rules.sanko s.board s.prisoners true) := by
                simp [State.play?, playing, Rules.sanko]
              by_cases own : s.toMove = owner
              · by_cases clear : Clear g owner s.board
                · refine ⟨.choose (by simp [own]) .pass ⟨_, passStep⟩ ?_⟩
                  intro t step
                  exact Classical.choice (next step (safe_pass enough safe playing step (fun _ => clear)))
                · have intruder : ∃ p ∈ g.territory, s.board p = some owner.other := by
                    unfold Clear at clear
                    push Not at clear
                    obtain ⟨p, inside, occupied⟩ := clear
                    exact ⟨p, inside, occupied⟩
                  obtain ⟨p, inTerritory, occupied⟩ := intruder
                  obtain ⟨room, chosen, inside⟩ := Finset.mem_biUnion.mp inTerritory
                  obtain ⟨q, qRoom, qEmpty⟩ := safe.holds.2 room chosen
                  have legal := legal_owner_fill (by simpa only [own] using safe.holds) playing
                    (by simpa only [own] using safe.protection) chosen qRoom qEmpty
                  refine ⟨.choose (by simp [own]) (.place q) legal ?_⟩
                  intro t step
                  exact Classical.choice (next step (safe_stone safe playing step
                    (fun _ => ⟨room, chosen, qRoom, p, inside, occupied⟩)))
              · refine ⟨.respond (by simpa using own) ⟨.pass, _, passStep⟩ ?_⟩
                intro m t step
                cases m with
                | place p => exact Classical.choice (next step (safe_stone safe playing step
                    (fun same => False.elim (own same))))
                | pass => exact Classical.choice (next step (safe_pass enough safe playing step
                    (fun same => False.elim (own same))))
                | resign => exact Classical.choice (next step (safe_opponent_resign safe playing step own))
        · refine ⟨.stop ⟨o, finished⟩ ⟨o, finished⟩ ?_⟩
          intro other result
          have equal : other = o := Phase.finished.inj (result.symm.trans finished)
          simpa only [equal] using good
  exact general s.terminationRank s rfl
    ⟨holds, valid, protection, fun _ => passes, fun h => False.elim (continues h), Or.inl playing⟩

end Go.PureEyeFamily
