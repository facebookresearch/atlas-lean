/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.DFA

/-!
# Team DFA games with communication

Two team players, indexed by `false` and `true`, play against an adversary. In each round the
adversary gives each player a private bit. The players can exchange fixed-length messages before
and after they each submit their own bit. A player's strategy uses only its local history and
what it has seen by the current phase. Only the four move bits feed the DFA.

See Coulombe and Lynch, [Characterizing the decidability of finite state automata team games with
communication](https://arxiv.org/abs/2209.10324v1), §§1.1–1.2, Definitions 1–2, and §3,
Definition 3 for the rate-limited policies. The model does not assert decidability results.
-/

@[expose] public section

namespace Cslib.Games

/-- A finite binary DFA whose accepting states win for the team, together with a disjoint set of
states that win for the adversary. Their union is the set of terminal states. -/
structure TeamDFA (Q : Type*) [Finite Q] where
  /-- The binary automaton that processes moves. -/
  automaton : DFA Bool Q
  /-- The adversary's winning states. -/
  adversaryWins : Set Q
  /-- No outcome state is winning for both sides. -/
  disjoint : Disjoint automaton.accept adversaryWins

namespace TeamDFA

/-- A finite unary state machine scheduling the number of bits sent by each player before and
after the team's moves. The index is the sender, with `false` for player zero. -/
structure Policy (P : Type*) [Finite P] where
  /-- Initial policy state. -/
  start : P
  /-- Advance the policy by one round. -/
  next : P → P
  /-- Number of bits each player sends in the mid-round exchange. -/
  midBits : P → Bool → ℕ
  /-- Number of bits each player sends in the end-of-round exchange. -/
  endBits : P → Bool → ℕ

variable {Q P : Type*} [Finite Q] [Finite P]

/-- The schedule for the original game has no communication in either phase. -/
def Policy.silent : Policy Unit := ⟨(), id, fun _ _ => 0, fun _ _ => 0⟩

/-- The policy state before round `n`, with the first round numbered zero. -/
def Policy.stateAt (C : Policy P) (n : ℕ) : P := (C.next^[n]) C.start

/-- After `N` initial rounds, every aligned block of `r > 0` rounds uses exactly `x i` bits
sent by player `i`, counting both exchanges. -/
def Policy.IsRateLimited (C : Policy P) (r : ℕ) (x : Bool → ℕ) (N : ℕ) : Prop :=
  0 < r ∧ ∀ l i, ((List.range r).map (fun j =>
    let p := C.stateAt (N + l * r + j)
    C.midBits p i + C.endBits p i)).sum = x i

/-- One completed round as remembered by one team player. No automaton state or private move of
its teammate is included. -/
structure LocalRound where
  /-- The adversary bit disclosed to this player. -/
  input : Bool
  /-- The mid-round message this player sent. -/
  midSent : List Bool
  /-- The mid-round message it received. -/
  midReceived : List Bool
  /-- This player's own submitted bit. -/
  move : Bool
  /-- The end-of-round message it sent. -/
  endSent : List Bool
  /-- The end-of-round message it received. -/
  endReceived : List Bool

/-- A player's local strategy. Completed rounds are newest first. Each message is chosen before
receiving the teammate's message in the same exchange. The policy state is public. -/
structure Strategy (C : Policy P) (i : Bool) where
  /-- Send the mid-round message from the local history and this round's private input. -/
  sendMid (p : P) : List LocalRound → Bool → Fin (C.midBits p i) → Bool
  /-- Choose a move after the mid-round exchange, using sent and received messages in that order. -/
  chooseMove (p : P) : List LocalRound → Bool → (Fin (C.midBits p i) → Bool) →
    (Fin (C.midBits p (!i)) → Bool) → Bool
  /-- Send the end-of-round message after making this player's move. The last input before the
  result is that move, not the teammate's move. -/
  sendEnd (p : P) : List LocalRound → Bool → (Fin (C.midBits p i) → Bool) →
    (Fin (C.midBits p (!i)) → Bool) → Bool → Fin (C.endBits p i) → Bool

/-- The DFA state and two separate local histories after a prefix of rounds. -/
structure Position (Q : Type*) where
  /-- Actual DFA state, not a team observation. -/
  state : Q
  /-- Each player's local history, newest round first. -/
  past : Bool → List LocalRound

variable (G : TeamDFA Q) (C : Policy P)

/-- Compute one full round. The DFA reads `b₀, b₁, m₀, m₁` in order; communication changes the
players' information, not the DFA's input alphabet or the four submitted bits. -/
def round (s : (i : Bool) → Strategy C i) (p : P) (before : Position Q) (b : Bool → Bool) :
    Position Q :=
  let mid i := (s i).sendMid p (before.past i) (b i)
  let move i := (s i).chooseMove p (before.past i) (b i) (mid i) (mid (!i))
  let ending i := (s i).sendEnd p (before.past i) (b i) (mid i) (mid (!i)) (move i)
  ⟨G.automaton.evalFrom before.state [b false, b true, move false, move true], fun i =>
    ⟨b i, List.ofFn (mid i), List.ofFn (mid (!i)), move i, List.ofFn (ending i),
      List.ofFn (ending (!i))⟩ :: before.past i⟩

/-- Evaluate `n` rounds from the initial state against given pairs of adversary bits. This total
prefix evaluator does not stop at terminal states; `WinsAgainst` considers only the first hit. -/
def play (s : (i : Bool) → Strategy C i) (b : ℕ → Bool → Bool) : ℕ → Position Q
  | 0 => ⟨G.automaton.start, fun _ => []⟩
  | n + 1 => G.round C s (C.stateAt n) (play s b n) (b n)

/-- The first terminal state is reached in finitely many rounds and wins for the team. A play
with no terminal state is not a win, and no later state can override a first terminal state. -/
def WinsAgainst (s : (i : Bool) → Strategy C i) (b : ℕ → Bool → Bool) : Prop :=
  ∃ n, (G.play C s b n).state ∈ G.automaton.accept ∧
    ∀ k < n, (G.play C s b k).state ∉ G.automaton.accept ∪ G.adversaryWins

/-- One pair of local strategies wins against every adversary. Quantifying over all bit streams
covers adaptive adversaries as well: every actual play yields one such stream, and each stream
can be chosen without looking at the DFA. -/
def HasWinningTeam : Prop :=
  ∃ s : (i : Bool) → Strategy C i, ∀ b : ℕ → Bool → Bool, G.WinsAgainst C s b

/-- A forced team win in the original game, with zero messages in both phases. -/
def HasWinningTeamWithoutCommunication : Prop := G.HasWinningTeam Policy.silent

end TeamDFA
end Cslib.Games
