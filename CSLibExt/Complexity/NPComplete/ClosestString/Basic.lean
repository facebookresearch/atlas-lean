/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClosestStringDefs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Hamming distance between strings read as lists of bit pairs

A string of even length is a list of bit pairs. The Hamming distance of two such strings is the sum
of the distances of their pairs (`hd_ofFn`), and every string of length `2 * m` is `ofFn m p` for a
function `p` giving its pair at each index (`exists_ofFn`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ClosestString

/-- The Hamming distance of two strings: the number of positions, within the shorter length, at
which they differ.

Source: derived here. -/
def hd (c s : List Bool) : ℕ := ((List.zip c s).filter (fun p => !(p.1 == p.2))).length

/-- The two bits of a pair.

Source: derived here. -/
def pairBits (p : Bool × Bool) : List Bool := [p.1, p.2]

/-- The string of the first `m` pairs of the function `p`.

Source: derived here. -/
def ofFn (m : ℕ) (p : ℕ → Bool × Bool) : List Bool := ((List.range m).map p).flatMap pairBits

/-- The number of positions at which two pairs differ.

Source: derived here. -/
def hd2 (p q : Bool × Bool) : ℕ := (if p.1 = q.1 then 0 else 1) + (if p.2 = q.2 then 0 else 1)

/-- The number of ones in a pair.

Source: derived here. -/
def ones (p : Bool × Bool) : ℕ := (if p.1 then 1 else 0) + (if p.2 then 1 else 0)

theorem ofFn_zero (p : ℕ → Bool × Bool) : ofFn 0 p = [] := rfl

theorem ofFn_succ (m : ℕ) (p : ℕ → Bool × Bool) : ofFn (m + 1) p = ofFn m p ++ pairBits (p m) := by
  simp [ofFn, List.range_succ]

theorem length_ofFn (m : ℕ) (p : ℕ → Bool × Bool) : (ofFn m p).length = 2 * m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [ofFn_succ, List.length_append, ih]; simp [pairBits]; omega

theorem hd_append {a b c d : List Bool} (h : a.length = c.length) :
    hd (a ++ b) (c ++ d) = hd a c + hd b d := by
  simp [hd, List.zip_append h, List.filter_append]

theorem hd_pairBits (p q : Bool × Bool) : hd (pairBits p) (pairBits q) = hd2 p q := by
  rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [hd, pairBits, hd2]

theorem hd_ofFn (m : ℕ) (p r : ℕ → Bool × Bool) :
    hd (ofFn m p) (ofFn m r) = ∑ i ∈ Finset.range m, hd2 (p i) (r i) := by
  induction m with
  | zero => simp [ofFn_zero, hd]
  | succ m ih =>
    rw [ofFn_succ, ofFn_succ, hd_append (by rw [length_ofFn, length_ofFn]), ih,
      hd_pairBits, Finset.sum_range_succ]

theorem ofFn_congr (m : ℕ) {p r : ℕ → Bool × Bool} (h : ∀ i < m, p i = r i) :
    ofFn m p = ofFn m r := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [ofFn_succ, ofFn_succ, ih (fun i hi => h i (by omega)), h m (by omega)]

theorem exists_ofFn (m : ℕ) : ∀ c : List Bool, c.length = 2 * m → ∃ p, c = ofFn m p := by
  induction m with
  | zero =>
    intro c hc
    exact ⟨fun _ => (false, false), by simp at hc; simp [hc, ofFn_zero]⟩
  | succ m ih =>
    intro c hc
    obtain ⟨p, hp⟩ := ih (c.take (2 * m)) (by simp; omega)
    have h2 : (c.drop (2 * m)).length = 2 := by simp; omega
    obtain ⟨x, y, hxy⟩ := List.length_eq_two.mp h2
    refine ⟨fun i => if i = m then (x, y) else p i, ?_⟩
    have hs : ofFn m (fun i => if i = m then (x, y) else p i) = ofFn m p :=
      ofFn_congr m fun i hi => by simp [show i ≠ m by omega]
    rw [ofFn_succ, hs, ← hp]
    simp only [ite_true, pairBits]
    conv_lhs => rw [← List.take_append_drop (2 * m) c, hxy]

end MetaMathlibExt.Complexity.NPComplete.ClosestString
