/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.OneTapeMachine
public import Mathlib.Data.List.Palindrome
import Mathlib.Data.List.Induction

/-!
# Deciding binary palindromes by erasing pairs

Each round erases the first bit of the remaining word, stores its value in the control, and
scans to the opposite end. A mismatch rejects. A match erases the last bit and sends the
head back to the start of the shorter word. No work symbols are needed.
-/

@[expose] public section

namespace CSLibExt.Computability.OneTapeMachine

/-- **Endpoint-erasing palindrome decider.** States `3,4` carry the first bit to the right;
`5,6` compare it with the last bit; `7` returns left after a successful comparison. An empty
remainder or an unpaired center bit leads to acceptance.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 6 (Fall 2016),
Exercise 1(a), p. 16 (PDF p. 117),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for a palindrome decider on a semi-infinite tape with an optional left marker.
This endpoint-erasing table on an integer-indexed tape with blank 0 and input symbols 1 and 2 is
defined here. -/
def palindromeDecider : Machine where
  extraSymbols := 0
  extraStates := 5
  transition q s := match q.val, s.val with
    | 0, 0 | 5, 0 | 6, 0 => (1, 0, .stay)
    | 0, 1 => (3, 0, .right)
    | 0, 2 => (4, 0, .right)
    | 3, 0 => (5, 0, .left)
    | 4, 0 => (6, 0, .left)
    | 3, _ | 4, _ => (q, s, .right)
    | 5, 1 | 6, 2 => (7, 0, .left)
    | 5, _ | 6, _ => (2, s, .stay)
    | 7, 0 => (0, 0, .right)
    | 7, _ => (7, s, .left)
    | _, _ => (q, s, .stay)

private abbrev M := palindromeDecider
private abbrev Q := Fin (M.extraStates + 3)
private abbrev Sym := Fin (M.extraSymbols + 3)
private abbrev bit := inputSymbol M
private def seek (b : Bool) : Q := if b then 4 else 3
private def compareAtEnd (b : Bool) : Q := if b then 6 else 5
private def verdict (w : List Bool) : Q := if w.reverse = w then 1 else 2

private theorem verdict_pair (a b : Bool) (s : List Bool) :
    verdict (a :: (s ++ [b])) = if a = b then verdict s else 2 := by
  by_cases h : b = a
  · subst b; simp [verdict]
  · simp [verdict, h, Ne.symm h]

-- A copy of the live word at an arbitrary integer offset, blank everywhere else.
private def word (s : List Bool) (p z : ℤ) : Sym :=
  if z < p then 0 else (s[(z - p).toNat]?).elim 0 bit

private theorem outside {s : List Bool} {p z : ℤ} (h : z < p ∨ p + s.length ≤ z) :
    word s p z = 0 := by
  by_cases hz : z < p
  · simp [word, hz]
  · simp [word, hz, List.getElem?_eq_none (show s.length ≤ (z - p).toNat by omega)]

private theorem inside {s : List Bool} {p z : ℤ} (hp : p ≤ z) (hz : z < p + s.length) :
    ∃ b, word s p z = bit b := by
  have h : (z - p).toNat < s.length := by omega
  exact ⟨s[(z - p).toNat], by simp [word, not_lt.mpr hp, List.getElem?_eq_getElem h]⟩

private theorem firstCell (a : Bool) (s : List Bool) (p : ℤ) : word (a :: s) p p = bit a := by
  simp [word]

private theorem lastCell (s : List Bool) (b : Bool) (p : ℤ) :
    word (s ++ [b]) p (p + s.length) = bit b := by
  simp [word, show ¬p + (s.length : ℤ) < p by omega,
    show p + (s.length : ℤ) - p = s.length by omega]

private theorem eraseFirst (a : Bool) (s : List Bool) (p : ℤ) :
    Function.update (word (a :: s) p) p 0 = word s (p + 1) := by
  funext z
  by_cases h : z = p
  · subst z; rw [Function.update_self, outside (Or.inl (by omega))]
  · rw [Function.update_of_ne h]
    by_cases hz : z < p
    · simp [word, hz, show z < p + 1 by omega]
    · have shift : (z - p).toNat = (z - (p + 1)).toNat + 1 := by omega
      simp [word, hz, show ¬z < p + 1 by omega, shift]

private theorem eraseLast (s : List Bool) (b : Bool) (p : ℤ) :
    Function.update (word (s ++ [b]) p) (p + s.length) 0 = word s p := by
  funext z
  by_cases h : z = p + s.length
  · subst z; rw [Function.update_self, outside (Or.inr le_rfl)]
  · rw [Function.update_of_ne h]
    by_cases hz : (z - p).toNat < s.length
    · simp [word, List.getElem?_append_left hz]
    · by_cases hb : z < p
      · simp [word, hb]
      · rw [outside (Or.inr (by simp; omega)), outside (Or.inr (by omega))]

private abbrev At (w : List Bool) (t : ℕ) (q : Q) (p : ℤ) (τ : ℤ → Sym) :=
  run M w t = ⟨q, p, τ⟩

private theorem tick {w t q p τ q' a d} (h : At w t q p τ) (live : q ≠ 1 ∧ q ≠ 2)
    (action : M.transition q (τ p) = (q', a, d)) :
    At w (t + 1) q' (p + d.displacement) (Function.update τ p a) := by
  unfold At
  rw [run, Function.iterate_succ_apply', ← run, h, step]
  simp [live.1, live.2, action]

private theorem move {w t q p τ q' d} (h : At w t q p τ) (live : q ≠ 1 ∧ q ≠ 2)
    (action : M.transition q (τ p) = (q', τ p, d)) : At w (t + 1) q' (p + d.displacement) τ := by
  simpa using tick h live action

private theorem traverse {w t q p τ} (k : ℕ) (d : Move) (h : At w t q p τ) (live : q ≠ 1 ∧ q ≠ 2)
    (scan : ∀ i : ℕ, i < k → let a := τ (p + i * d.displacement); M.transition q a = (q, a, d)) :
    At w (t + k) q (p + k * d.displacement) τ := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have next := move (ih (fun i hi => scan i (by omega))) live (scan k (by omega))
    have pos : p + k * d.displacement + d.displacement = p + (k + 1 : ℕ) * d.displacement := by
      cases d <;> simp only [Move.displacement] <;> omega
    rw [pos] at next
    exact next

-- On a nonempty word this finishes on the last remaining cell, or on the erased center.
private theorem reachEnd {w t p} (a : Bool) (s : List Bool) (h : At w t 0 p (word (a :: s) p)) :
    At w (t + 1 + s.length + 1) (compareAtEnd a) (p + s.length) (word s (p + 1)) := by
  have erase := tick (q' := seek a) (a := 0) (d := .right) h (by decide) (by
    rw [firstCell]; cases a <;> rfl)
  rw [eraseFirst] at erase
  have cross := traverse s.length .right erase (by cases a <;> decide) (by
    intro i hi
    obtain ⟨b, hb⟩ := inside (s := s) (p := p + 1) (z := p + 1 + i) (by omega) (by omega)
    have pos : p + Move.right.displacement + i * Move.right.displacement = p + 1 + i := by
      change p + 1 + i * 1 = _; omega
    rw [pos, hb]
    cases a <;> cases b <;> rfl)
  have atBlank : At w (t + 1 + s.length) (seek a) (p + 1 + s.length) (word s (p + 1)) := by
    simpa [Move.displacement] using cross
  have turn := move (q' := compareAtEnd a) (d := .left) atBlank (by cases a <;> decide) (by
    rw [outside (Or.inr le_rfl)]; cases a <;> rfl)
  have pos : p + 1 + s.length + Move.left.displacement = p + s.length := by
    change p + 1 + s.length + -1 = _; omega
  rwa [pos] at turn

private theorem returnLeft {w t p} (s : List Bool) (h : At w t 7 (p + s.length) (word s (p + 1))) :
    At w (t + s.length + 1) 0 (p + 1) (word s (p + 1)) := by
  have cross := traverse s.length .left h (by decide) (by
    intro i hi
    obtain ⟨b, hb⟩ := inside (s := s) (p := p + 1)
      (z := p + s.length + i * Move.left.displacement) (by change _ ≤ _ + _ * -1; omega)
      (by change _ + _ * -1 < _; omega)
    simpa only [hb] using (show M.transition 7 (bit b) = (7, bit b, .left) by cases b <;> rfl))
  have atBlank : At w (t + s.length) 7 p (word s (p + 1)) := by
    have pos : p + s.length + s.length * Move.left.displacement = p := by
      change p + s.length + s.length * -1 = _; omega
    rwa [pos] at cross
  exact move atBlank (by decide) (by rw [outside (Or.inl (by omega))]; rfl)

private theorem solve {w : List Bool} (s : List Bool) (p : ℤ) (t : ℕ) (h : At w t 0 p (word s p)) :
    ∃ u ≤ t + (s.length + 2) ^ 2, (run M w u).state = verdict s := by
  induction s using List.bidirectionalRec generalizing p t with
  | nil =>
    have done := move (q' := 1) (d := .stay) h (by decide) (by simp [word]; rfl)
    exact ⟨t + 1, by simp, congrArg Configuration.state done⟩
  | singleton a =>
    have endpos := reachEnd a [] h
    have done := move (q' := 1) (d := .stay) endpos (by cases a <;> decide) (by
      simp [word]; cases a <;> rfl)
    refine ⟨t + 1 + 0 + 1 + 1, by simp, ?_⟩
    simpa [verdict] using congrArg Configuration.state done
  | cons_append a s b ih =>
    have endpos := reachEnd a (s ++ [b]) h
    let k := t + 1 + (s ++ [b]).length + 1
    have atLast : At w k (compareAtEnd a) (p + 1 + s.length) (word (s ++ [b]) (p + 1)) := by
      have pos : p + ((s ++ [b]).length : ℤ) = p + 1 + s.length := by simp; omega
      rwa [pos] at endpos
    by_cases same : a = b
    · subst b
      have erase := tick (q' := 7) (a := 0) (d := .left) atLast (by cases a <;> decide) (by
        rw [lastCell]; cases a <;> rfl)
      rw [eraseLast] at erase
      have rewind : At w (k + 1) 7 (p + s.length) (word s (p + 1)) := by
        have pos : p + 1 + s.length + Move.left.displacement = p + s.length := by
          change p + 1 + s.length + -1 = _; omega
        rwa [pos] at erase
      obtain ⟨u, hu, hv⟩ := ih _ _ (returnLeft s rewind)
      refine ⟨u, ?_, by simpa [verdict_pair] using hv⟩
      simp [k, pow_two, Nat.add_mul, Nat.mul_add] at hu ⊢
      omega
    · have done := move (q' := 2) (d := .stay) atLast (by cases a <;> decide) (by
        rw [lastCell]; cases a <;> cases b <;> first | rfl | contradiction)
      refine ⟨_, ?_, by simpa [verdict_pair, same] using congrArg Configuration.state done⟩
      simp [k, pow_two, Nat.add_mul, Nat.mul_add]
      omega

/-- **Quadratic-time recognition of binary palindromes.** On every bit list of length $n$ this
machine halts within $(n + 2)^2$ steps. Its halting state is accepting exactly for a palindrome;
all other inputs reach the rejecting state.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 6 (Fall 2016),
Exercise 1(a), p. 16 (PDF p. 117),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for a binary palindrome decider on a semi-infinite tape, not a running time.
Correctness and the $(n+2)^2$ transition bound for this integer-tape machine are proved here. -/
theorem palindromeDecider_decidesWithin :
    DecidesWithin palindromeDecider {w | List.Palindrome w} (fun n => (n + 2) ^ 2) := by
  intro w
  have start : At w 0 0 0 (word w 0) := by
    change Configuration.mk (M := M) 0 0 (initial M w).tape = _
    congr 1
    funext z
    by_cases h : z < 0 <;> simp [word, initial, h, show (0 ≤ z) ↔ ¬z < 0 by omega]
  obtain ⟨t, ht, hv⟩ := solve w 0 0 start
  refine ⟨t, by simpa using ht, ?_⟩
  change (_ = 1 ∨ _ = 2) ∧ (_ = 1 ↔ w.Palindrome)
  rw [hv, List.Palindrome.iff_reverse_eq]
  by_cases pal : w.reverse = w <;> simp [verdict, pal]

end CSLibExt.Computability.OneTapeMachine
