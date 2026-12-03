/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Games.TeamDFA

namespace Cslib.Games.TeamDFA

private def shift : Fin 16 → Bool → Fin 16 := fun q b =>
  ⟨(2 * q.val + if b then 1 else 0) % 16, Nat.mod_lt _ (by decide)⟩

private def game : TeamDFA (Fin 16) where
  automaton := ⟨shift, 0, {9}⟩
  adversaryWins := ∅
  disjoint := by simp

-- One bit each before moving; only player zero sends a bit after moving.
private def exchange : Policy Unit := ⟨(), id, fun _ _ => 1, fun _ i => if i then 0 else 1⟩

private def share : (i : Bool) → Strategy exchange i := fun _ =>
  { sendMid := fun _ _ b _ => b
    chooseMove := fun _ _ _ _ incoming => incoming (0 : Fin 1)
    sendEnd := fun _ _ _ _ _ move _ => move }

private def bits : ℕ → Bool → Bool := fun _ i => !i

-- The teammate's input determines each move, so the DFA gets 1, 0, 0, 1, not 1, 0, 1, 0.
example : (game.play exchange share bits 1).state = 9 := by decide +kernel

example : ((game.play exchange share bits 1).past false).map LocalRound.midReceived =
    [[false]] := by decide +kernel

example : ((game.play exchange share bits 1).past true).map LocalRound.endReceived =
    [[false]] := by decide +kernel

example : ((game.play exchange share bits 1).past false).map LocalRound.endReceived =
    [[]] := by decide +kernel

example : exchange.IsRateLimited 3 (fun i => if i then 3 else 6) 2 := by
  refine ⟨by decide, fun _ i => ?_⟩
  cases i
  · change ((List.range 3).map fun _ => (2 : ℕ)).sum = 6
    decide +kernel
  · change ((List.range 3).map fun _ => (1 : ℕ)).sum = 3
    decide +kernel

-- The first round uses no bits; later rounds always send one per player.
private def warmup : Policy Bool := ⟨false, fun _ => true, fun p _ => if p then 1 else 0,
  fun _ _ => 0⟩

example : warmup.IsRateLimited 1 (fun _ => 1) 1 := by
  refine ⟨by decide, fun l i => ?_⟩
  change (if warmup.stateAt (1 + l * 1 + 0) then 1 else 0) + 0 = 1
  have hp : warmup.stateAt (1 + l * 1 + 0) = true := by
    rw [Nat.mul_one, Nat.add_zero, Nat.add_comm 1 l]
    simp [Policy.stateAt, Function.iterate_succ_apply', warmup]
  rw [hp]; rfl

example : ¬ warmup.IsRateLimited 1 (fun _ => 1) 0 := by
  rintro ⟨_, h⟩
  have hfirst := h 0 false
  change 0 = 1 at hfirst
  exact Nat.zero_ne_one hfirst

example : game.WinsAgainst exchange share bits := by
  refine ⟨1, ?_, fun k hk => ?_⟩
  · change (game.play exchange share bits 1).state = 9
    decide +kernel
  · have e : k = 0 := by omega
    subst k
    change (0 : Fin 16) ∉ ({9} : Set (Fin 16)) ∪ ∅
    simp

private def adversaryStartsWinning : TeamDFA (Fin 16) where
  automaton := game.automaton
  adversaryWins := {0}
  disjoint := Set.disjoint_left.mpr fun x ht ha => by
    have ht' : x = (9 : Fin 16) := ht
    have ha' : x = (0 : Fin 16) := ha
    exact (by decide : (9 : Fin 16) ≠ 0) (ht'.symm.trans ha')

-- The prefix evaluator still reaches 9, but that cannot override the earlier terminal state.
example : (adversaryStartsWinning.play exchange share bits 1).state = 9 := by decide +kernel

example : ¬ adversaryStartsWinning.WinsAgainst exchange share bits := by
  rintro ⟨n, hn, hfirst⟩
  cases n with
  | zero =>
    change (0 : Fin 16) = 9 at hn
    exact (by decide : (0 : Fin 16) ≠ 9) hn
  | succ n =>
    apply hfirst 0 (Nat.zero_lt_succ n)
    exact Or.inr rfl

private def silentMoves : (i : Bool) → Strategy Policy.silent i := fun _ =>
  { sendMid := fun _ _ _ j => j.elim0
    chooseMove := fun _ _ input _ _ => input
    sendEnd := fun _ _ _ _ _ _ j => j.elim0 }

-- Without the exchange, these strategies can use only their own inputs: the DFA gets 1, 0, 1, 0.
example : (game.play Policy.silent silentMoves bits 1).state = 10 := by decide +kernel

-- Player one moves with the end-of-round bit it received in the previous round.
private def replay : (i : Bool) → Strategy exchange i := fun _ =>
  { sendMid := fun _ _ b _ => b
    chooseMove := fun _ past _ _ _ => match past with
      | r :: _ => r.endReceived.headD false
      | [] => false
    sendEnd := fun _ _ input _ _ _ _ => input }

private def firstRoundOnly : ℕ → Bool → Bool := fun n i => n == 0 && !i

private def echo : (i : Bool) → Strategy warmup i := fun _ =>
  { sendMid := fun _ _ b _ => b
    chooseMove := fun _ _ b _ _ => b
    sendEnd := fun _ _ _ _ _ _ j => j.elim0 }

-- One decisive round: each player must submit the bit its teammate received.
private def relay : Fin 17 → Bool → Fin 17 := fun q b =>
  if q = 16 then (if b then 1 else 0)
  else ⟨(2 * q.val + if b then 1 else 0) % 16,
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)⟩

private def coordination : TeamDFA (Fin 17) where
  automaton := ⟨relay, 16, {q | q.val ∈ [0, 6, 9, 15]}⟩
  adversaryWins := {q | q.val ∉ [0, 6, 9, 15] ∧ q ≠ 16}
  disjoint := Set.disjoint_left.mpr fun _ hx hy => hy.1 hx

private theorem relay_round (x y : Bool) :
    (relay (relay (relay (relay 16 x) y) y) x).val ∈ [0, 6, 9, 15] := by
  revert x y
  decide +kernel

private theorem relay_mismatch (x y : Bool) :
    (relay (relay (relay (relay 16 false) (!x)) x) y).val ∉ [0, 6, 9, 15] ∧
      relay (relay (relay (relay 16 false) (!x)) x) y ≠ 16 := by
  revert x y
  decide +kernel

-- Without messages, the first round depends on each player's own input only.
private theorem silent_first_round (s : (i : Bool) → Strategy Policy.silent i)
    (b : ℕ → Bool → Bool) :
    (coordination.play Policy.silent s b 1).state =
      relay (relay (relay (relay 16 (b 0 false)) (b 0 true))
        ((s false).chooseMove () [] (b 0 false) ((s false).sendMid () [] false)
          ((s true).sendMid () [] false)))
        ((s true).chooseMove () [] (b 0 true) ((s true).sendMid () [] false)
          ((s false).sendMid () [] false)) := by
  have h₀ : (s false).sendMid () [] (b 0 false) = (s false).sendMid () [] false :=
    funext fun j => j.elim0
  have h₁ : (s true).sendMid () [] (b 0 true) = (s true).sendMid () [] false :=
    funext fun j => j.elim0
  change relay (relay (relay (relay 16 (b 0 false)) (b 0 true))
      ((s false).chooseMove () [] (b 0 false) ((s false).sendMid () [] (b 0 false))
        ((s true).sendMid () [] (b 0 true))))
      ((s true).chooseMove () [] (b 0 true) ((s true).sendMid () [] (b 0 true))
        ((s false).sendMid () [] (b 0 false))) = _
  rw [h₀, h₁]

-- Each player's record holds its own input, messages and move, and only the teammate's messages.
example : ((game.play exchange share bits 1).past false).map (fun r =>
    (r.input, r.midSent, r.midReceived, r.move, r.endSent, r.endReceived)) =
    [(true, [true], [false], false, [false], [])] := by decide +kernel

example : ((game.play exchange share bits 1).past true).map (fun r =>
    (r.input, r.midSent, r.midReceived, r.move, r.endSent, r.endReceived)) =
    [(false, [false], [true], true, [], [false])] := by decide +kernel

-- The first round feeds 1, 0, 0, 0. In the second, player one replays player zero's first input,
-- which it received at the end of the first round, so the DFA reads 0, 0, 0, 1.
example : (game.play exchange replay firstRoundOnly 2).state = 1 := by decide +kernel

-- The schedule advances once per round: no bits in the first round, one bit each in the second.
example : ((game.play warmup echo bits 2).past false).map LocalRound.midReceived =
    [[false], []] := by decide +kernel

-- With one bit each way, the team relays its inputs and wins in the first round.
example : coordination.HasWinningTeam exchange := by
  refine ⟨share, fun b => ⟨1, relay_round (b 0 false) (b 0 true), fun k hk => ?_⟩⟩
  have e : k = 0 := by omega
  subst e
  rintro (h | h)
  · exact (show (16 : Fin 17).val ∉ [0, 6, 9, 15] by decide) h
  · exact h.2 rfl

-- Without communication the adversary sends player one the opposite of player zero's move.
example : ¬ coordination.HasWinningTeamWithoutCommunication := by
  rintro ⟨s, hs⟩
  let m := (s false).chooseMove () [] false ((s false).sendMid () [] false)
    ((s true).sendMid () [] false)
  obtain ⟨n, hn, hfirst⟩ := hs fun _ i => i && !m
  have hadv : (coordination.play Policy.silent s (fun _ i => i && !m) 1).state ∈
      coordination.adversaryWins := by
    rw [silent_first_round]
    exact relay_mismatch m _
  cases n with
  | zero => exact (show (16 : Fin 17).val ∉ [0, 6, 9, 15] by decide) hn
  | succ n =>
    cases n with
    | zero => exact Set.disjoint_left.mp coordination.disjoint hn hadv
    | succ n => exact hfirst 1 (by omega) (Or.inr hadv)

example : ¬ exchange.IsRateLimited 0 (fun _ => 0) 0 := by
  intro h
  exact (Nat.lt_irrefl 0) h.1

end Cslib.Games.TeamDFA
