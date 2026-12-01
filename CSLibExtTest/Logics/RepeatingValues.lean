/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.RepeatingValues

namespace Cslib.Logic.LRV.Tests

private abbrev V := Valuation Unit Unit ℕ
private def a : V := ⟨fun _ => true, fun _ => 7⟩
private def b : V := ⟨fun _ => false, fun _ => 7⟩
private def c : V := ⟨fun _ => true, fun _ => 9⟩
private def word : Word V := .finite [a, b, c]

private theorem at0 : word.lookup 0 = some a := by
  rw [word, Word.lookup_finite]
  rfl

private theorem at1 : word.lookup 1 = some b := by
  rw [word, Word.lookup_finite]
  rfl

private theorem at2 : word.lookup 2 = some c := by
  rw [word, Word.lookup_finite]
  rfl

-- A negative offset can refer to an earlier position but cannot wrap around the start.
example : (Formula.offsetEq () (-1) ()).Satisfies word 1 :=
  Formula.satisfies_offsetEq.mpr ⟨0, b, a, by decide, at1, at0, rfl⟩

example : ¬(Formula.offsetEq () (-1) ()).Satisfies word 0 := by
  intro h
  obtain ⟨j, _, _, hj, _⟩ := Formula.satisfies_offsetEq.mp h
  omega

-- The same current value has both an equal and a different strict future witness.
example : (Formula.obligation .future .equal () .top ()).Satisfies word 0 := by
  apply Formula.satisfies_obligation.mpr
  exact ⟨1, a, b, Direction.future_relates.mpr (by decide), at0, at1,
    Comparison.equal_relates.mpr rfl, Formula.satisfies_top.mpr (Word.valid_of_lookup at1)⟩

example : (Formula.obligation .future .different () .top ()).Satisfies word 0 := by
  apply Formula.satisfies_obligation.mpr
  exact ⟨2, a, c, Direction.future_relates.mpr (by decide), at0, at2,
    Comparison.different_relates.mpr (by decide),
    Formula.satisfies_top.mpr (Word.valid_of_lookup at2)⟩

-- The guard is tested at the witness (true at 2), not at the current position (false at 1).
example : (Formula.obligation .future .different () (.atom ()) ()).Satisfies word 1 := by
  apply Formula.satisfies_obligation.mpr
  exact ⟨2, b, c, Direction.future_relates.mpr (by decide), at1, at2,
    Comparison.different_relates.mpr (by decide), Formula.satisfies_atom.mpr ⟨c, at2, rfl⟩⟩

-- A last position cannot itself witness a future obligation.
example : ¬(Formula.obligation .future .equal () .top ()).Satisfies word 2 := by
  intro h
  obtain ⟨j, _, v, hj, _, hv, _⟩ := Formula.satisfies_obligation.mp h
  have hlt := Direction.future_relates.mp hj
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
  have ho : word.lookup (k + 3) = none := by
    rw [word, Word.lookup_finite]
    rfl
  rw [ho] at hv
  cases hv

-- The current value cannot be its own strict past witness, even when the guard holds now.
example : ¬(Formula.obligation .past .equal () (.atom ()) ()).Satisfies word 0 := by
  intro h
  obtain ⟨j, _, _, hj, _⟩ := Formula.satisfies_obligation.mp h
  exact Nat.not_lt_zero j (Direction.past_relates.mp hj)

-- Ordinary since, unlike a remote obligation, allows the current position as the witness.
example : (Formula.since (.neg .top) (.atom ())).Satisfies word 0 := by
  apply Formula.satisfies_since.mpr
  exact ⟨Word.valid_of_lookup at0, 0, Nat.le_refl _,
    Formula.satisfies_atom.mpr ⟨a, at0, rfl⟩, fun k hk hk' => by omega⟩

-- The translation retains the syntax tree, not merely its truth on infinite words.
example : (Formula.ofLTL (.until (.next (.atom false)) (.atom true)) : Formula Bool Unit) =
    .until (.next (.atom false)) (.atom true) := rfl

-- Conjunction and next can be true at an in-range position.
example : (Formula.conj .top (.next (.atom ())) : Formula Unit Unit).Satisfies word 1 := by
  simp only [Formula.Satisfies]
  exact ⟨Word.valid_of_lookup at1, Word.valid_of_lookup at1, c, at2, rfl⟩

example : (Formula.until .top (.atom ()) : Formula Unit Unit).Satisfies word 1 := by
  simp only [Formula.Satisfies]
  refine ⟨Word.valid_of_lookup at1, 2, by decide, ⟨c, at2, rfl⟩, fun k hlo hhi => ?_⟩
  have hk : k = 1 := by omega
  subst k
  exact Word.valid_of_lookup at1

private def env : Game.EnvStrategy Empty Empty Unit Unit ℕ :=
  fun past => ⟨Empty.elim, fun _ => past.length + 10⟩

private def copyNow : Game.SysStrategy Empty Empty Unit Unit ℕ :=
  fun _ current => ⟨Empty.elim, current.data⟩

-- The system sees the current environment move, including the change at the next round.
example : (Game.play env copyNow 1).data (.inr ()) = 11 := by
  rw [Game.play_sys_data]
  simp [env, copyNow, Game.history_length]

example : (Game.play env copyNow 0).data (.inl ()) = 10 := by
  rw [Game.play_env_data]
  simp [env, Game.history_length]

-- Equality at the same round is a winning objective for copying, against every environment.
example : Game.Wins (Formula.offsetEq (.inl ()) 0 (.inr ())) copyNow := by
  apply Game.wins_iff.mpr
  intro e
  apply Formula.satisfies_offsetEq.mpr
  refine ⟨0, Game.play e copyNow 0, Game.play e copyNow 0, by decide,
    Word.lookup_infinite _ _, Word.lookup_infinite _ _, ?_⟩
  rw [Game.play_env_data, Game.play_sys_data]
  rfl

-- Distinct variable roles: only the current false-variable and later true-variable agree.
private abbrev Role := Valuation Unit Bool ℕ
private def first : Role := ⟨fun _ => true, fun x => if x then 5 else 2⟩
private def last : Role := ⟨fun _ => false, fun x => if x then 2 else 9⟩
private def pairWord : Word Role := .finite [first, last]

private theorem pairAt0 : pairWord.lookup 0 = some first := rfl
private theorem pairAt1 : pairWord.lookup 1 = some last := rfl

private theorem pairLookup_lt {i : ℕ} {v : Role} (h : pairWord.lookup i = some v) : i < 2 := by
  by_contra! hi
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  have hn : pairWord.lookup (k + 2) = none := rfl
  rw [hn] at h
  cases h

private theorem pairAtom0 : (Formula.atom () : Formula Unit Bool).Satisfies pairWord 0 :=
  ⟨first, pairAt0, rfl⟩

private theorem pairNotAtom1 : ¬(Formula.atom () : Formula Unit Bool).Satisfies pairWord 1 := by
  rintro ⟨v, h, hb⟩
  rw [pairAt1, Option.some.injEq] at h
  subst v
  cases hb

example : (Formula.offsetEq false 1 true : Formula Unit Bool).Satisfies pairWord 0 :=
  ⟨1, first, last, by decide, pairAt0, pairAt1, rfl⟩

example : (Formula.offsetEq true (-1) false : Formula Unit Bool).Satisfies pairWord 1 :=
  ⟨0, last, first, by decide, pairAt1, pairAt0, rfl⟩

example : (Formula.obligation .future .equal false .top true : Formula Unit Bool).Satisfies
    pairWord 0 :=
  ⟨1, first, last, Direction.future_relates.mpr (by decide), pairAt0, pairAt1, rfl,
    Word.valid_of_lookup pairAt1⟩

-- An equal future datum does not witness disequality, even under the truth guard.
example : ¬(Formula.obligation .future .different false .top true : Formula Unit Bool).Satisfies
    pairWord 0 := by
  rintro ⟨j, x, y, hj, hx, hy, hne, _⟩
  have hlt := pairLookup_lt hy
  change 0 < j at hj
  obtain rfl : j = 1 := by omega
  rw [pairAt0, Option.some.injEq] at hx
  rw [pairAt1, Option.some.injEq] at hy
  subst x y
  exact hne rfl

-- Matching data alone do not suffice: the Boolean guard fails at the only possible witness.
example : ¬(Formula.obligation .future .equal false (.atom ()) true).Satisfies pairWord 0 := by
  rintro ⟨j, _, y, hj, _, hy, _, hg⟩
  have hlt := pairLookup_lt hy
  change 0 < j at hj
  obtain rfl : j = 1 := by omega
  exact pairNotAtom1 hg

example : ¬(Formula.obligation .future .equal false .top false : Formula Unit Bool).Satisfies
    pairWord 0 := by
  rintro ⟨j, x, y, hj, hx, hy, he, _⟩
  have hlt := pairLookup_lt hy
  change 0 < j at hj
  obtain rfl : j = 1 := by omega
  rw [pairAt0, Option.some.injEq] at hx
  rw [pairAt1, Option.some.injEq] at hy
  subst x y
  cases he

example : (Formula.obligation .past .equal true (.atom ()) false).Satisfies pairWord 1 :=
  ⟨0, last, first, Direction.past_relates.mpr (by decide), pairAt1, pairAt0, rfl, pairAtom0⟩

example : (Formula.since (.neg (.atom ())) (.atom ())).Satisfies pairWord 1 := by
  refine ⟨Word.valid_of_lookup pairAt1, 0, by decide, pairAtom0, ?_⟩
  intro k hlo hhi
  obtain rfl : k = 1 := by omega
  exact ⟨Word.valid_of_lookup pairAt1, pairNotAtom1⟩

example : ¬(Formula.since (.atom ()) (.atom ())).Satisfies pairWord 1 := by
  rintro ⟨_, j, hle, hq, hp⟩
  rcases Nat.lt_or_eq_of_le hle with hlt | rfl
  · exact pairNotAtom1 (hp 1 hlt (Nat.le_refl _))
  · exact pairNotAtom1 hq

example : (Formula.prev (.atom ())).Satisfies pairWord 1 :=
  ⟨Word.valid_of_lookup pairAt1, 0, rfl, pairAtom0⟩

example : ¬(Formula.prev .top : Formula Unit Bool).Satisfies pairWord 0 := by
  rintro ⟨_, j, hj, _⟩
  omega

private theorem pairInvalid2 : ¬pairWord.Valid 2 := by
  rintro ⟨v, hv⟩
  exact (by decide : ¬2 < 2) (pairLookup_lt hv)

-- A previous letter does not make an out-of-range starting position valid.
example : ¬(Formula.prev .top : Formula Unit Bool).Satisfies pairWord 2 :=
  fun h => pairInvalid2 h.1

example : ¬(Formula.next .top : Formula Unit Bool).Satisfies pairWord 1 :=
  fun h => pairInvalid2 h.2

example : ¬(Formula.neg .top : Formula Unit Bool).Satisfies pairWord 2 :=
  fun h => pairInvalid2 h.1

example : ¬(Formula.top : Formula Unit Bool).Satisfies pairWord 2 := pairInvalid2

example : ¬(Formula.until .top (.neg .top) : Formula Unit Bool).Satisfies pairWord 1 := by
  rintro ⟨_, _, _, ⟨hvalid, hnot⟩, _⟩
  exact hnot hvalid

private def future : Fragment := ⟨false, false, true, false⟩
private def pastOnly : Fragment := ⟨false, false, false, true⟩
private def unguardedOnly : Fragment := ⟨true, false, false, false⟩
private def equalityOnly : Fragment := ⟨false, true, false, false⟩

example : (Formula.prev (.atom ()) : Formula Unit Bool).InFragment future := trivial

-- A past obligation hidden under a future obligation's guard still fails the future fragment.
example : ¬(Formula.obligation .future .equal false
    (.conj .top (.obligation .past .equal true .top false)) true : Formula Unit Bool).InFragment
    future := by
  simp [Formula.InFragment, future]

example : ¬(Formula.obligation .future .equal false .top true : Formula Unit Bool).InFragment
    pastOnly := by
  simp [Formula.InFragment, pastOnly]

example : ¬(Formula.obligation .future .equal false (.atom ()) true).InFragment unguardedOnly := by
  simp [Formula.InFragment, unguardedOnly]

example : ¬(Formula.obligation .past .different false .top true : Formula Unit Bool).InFragment
    equalityOnly := by
  simp [Formula.InFragment, equalityOnly]

example : (Formula.conj (.atom (.inl ())) (.offsetEq (.inr ()) 0 (.inr ())) :
    Formula (Unit ⊕ Unit) (Unit ⊕ Unit)).SingleSided := by
  trivial

example : ¬(Formula.offsetEq (.inr ()) 0 (.inl ()) : Formula Unit (Unit ⊕ Unit)).SingleSided := by
  simp [Formula.SingleSided, Formula.AllData]

example : ¬(Formula.obligation .future .equal (.inr ())
    (.next (.offsetEq (.inl ()) 0 (.inr ()))) (.inr ()) :
    Formula Unit (Unit ⊕ Unit)).SingleSided := by
  simp [Formula.SingleSided, Formula.AllData]

-- Inspect the actual chronological history, not just its length.
example : (Game.history env copyNow 3).map (fun v => v.data (.inr ())) = [10, 11, 12] := rfl

private def zeroMove : Game.SysStrategy Empty Empty Unit Unit ℕ :=
  fun _ _ => ⟨Empty.elim, fun _ => 0⟩

-- A favorable zero-valued environment would accept, but this one shows the strategy loses.
example : ¬Game.Wins (Formula.offsetEq (.inl ()) 0 (.inr ())) zeroMove := by
  intro h
  obtain ⟨j, x, y, hj, hx, hy, he⟩ := Formula.satisfies_offsetEq.mp (h env)
  obtain rfl : j = 0 := by omega
  rw [Word.lookup_infinite, Option.some.injEq] at hx hy
  subst x y
  cases he

example : Game.HasWinningStrategy ℕ
    (Formula.offsetEq (.inl ()) 0 (.inr ()) : Formula (Empty ⊕ Empty) (Unit ⊕ Unit)) := by
  refine ⟨copyNow, fun e => ?_⟩
  refine ⟨0, Game.play e copyNow 0, Game.play e copyNow 0, by decide, rfl, rfl, rfl⟩

example : ¬Game.HasWinningStrategy ℕ
    (Formula.neg .top : Formula (Empty ⊕ Empty) (Unit ⊕ Unit)) := by
  rintro ⟨s, hs⟩
  obtain ⟨hv, hn⟩ := hs env
  exact hn hv

end Cslib.Logic.LRV.Tests
