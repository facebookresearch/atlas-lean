/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.OneTapeMachine

/-!
# Unary powers of two on a single tape

The unspent input lies immediately left of a work block. A round consumes one input tally
and changes a work block of length `k` to one of length `2*k + 1`: it keeps the consumed
cell and makes a fresh copy of every old work cell. Thus the quantity being doubled is
`k + 1`, initially one. The final sweep prints this last extra one explicitly.
-/

@[expose] public section

namespace CSLibExt.Computability.OneTapeMachine

/-- **Unary power-of-two writer.** The first scan finds the right edge of the input. State `3`
restores work cells on its way left, then starts another round at an input tally or starts the
output pass at a blank. Symbols `3`, `4`, and `5` distinguish unprocessed work, processed work,
and copies made in the current round.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 6 (Fall 2016),
Exercise 2(c), p. 16 (PDF p. 117),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for a standard semi-infinite-tape machine mapping a unary tally of length $n$
to one of length $2^n$. The register states and work-symbol table for the integer-indexed tape
are defined here. -/
def unaryPowerWriter : Machine where
  extraSymbols := 3
  extraStates := 7
  transition q s := match q.val, s.val with
    | 0, 0 => (3, 0, .left)
    | 0, _ => (0, s, .right)
    | 3, 0 => (8, 0, .right)
    | 3, 2 => (4, 4, .right)
    | 3, _ => (3, 3, .left)
    | 4, 0 => (3, 0, .left)
    | 4, 3 => (5, 4, .right)
    | 4, _ => (4, s, .right)
    | 5, 0 => (6, 5, .left)
    | 5, _ => (5, s, .right)
    | 6, 4 => (4, 4, .right)
    | 6, _ => (6, s, .left)
    | 8, 0 => (9, 2, .left)
    | 8, _ => (8, 2, .right)
    | 9, 0 => (1, 0, .right)
    | 9, _ => (9, s, .left)
    | _, _ => (q, s, .stay)

private abbrev M := unaryPowerWriter
private abbrev Sym := Fin (M.extraSymbols + 3)
private abbrev Q := Fin (M.extraStates + 3)
private abbrev Tape := ℤ → Sym

-- Half-open intervals, in order: input, processed cells, unprocessed cells, new copies,
-- cells already restored by the backward sweep. Both exterior intervals are blank.
private def layout (n i j k e z : ℤ) : Sym :=
  if z < 0 then 0 else if z < n then 2 else if z < i then 4 else if z < j then 3
  else if z < k then 5 else if z < e then 3 else 0

private abbrev work (n e : ℤ) := layout n n n n e
private abbrev ones (e : ℤ) := work e e

private def Here (w : List Bool) (q : Q) (z : ℤ) (s : Tape) : Prop :=
  ∃ t, run M w t = ⟨q, z, s⟩

private theorem advance {w q q' z z' s s' a b d} (start : Here w q z s)
    (live : q ≠ 1 ∧ q ≠ 2) (ins : M.transition q a = (q', b, d)) (read : s z = a)
    (pos : z + d.displacement = z') (write : ∀ x, (if x = z then b else s x) = s' x) :
    Here w q' z' s' := by
  obtain ⟨t, ht⟩ := start
  refine ⟨t + 1, ?_⟩
  rw [run, Function.iterate_succ_apply', ← run, ht, step]
  have upd : Function.update s z b = s' := funext fun x => by
    simpa [Function.update_apply] using write x
  simp [live.1, live.2, read, ins, pos, upd]

-- Induct over a finite interval of head positions. These counters occur only in the proof.
private theorem ascend {P : ℤ → Prop} {a b : ℤ} (hab : a ≤ b) (ha : P a)
    (next : ∀ x, a ≤ x → x < b → P x → P (x + 1)) : P b := by
  have go (k : ℕ) (hk : a + k ≤ b) : P (a + k) := by
    induction k with
    | zero => simpa using ha
    | succ k ih =>
      rw [show a + (k + 1 : ℕ) = (a + k) + 1 by omega]
      exact next _ (by omega) (by omega) (ih (by omega))
  have endpos : a + ((b - a).toNat : ℤ) = b := by omega
  exact endpos ▸ go (b - a).toNat (by omega)

private theorem descend {P : ℤ → Prop} {a b : ℤ} (hab : b ≤ a) (ha : P a)
    (next : ∀ x, b < x → x ≤ a → P x → P (x - 1)) : P b := by
  have run := ascend (P := fun x => P (-x)) (a := -a) (b := -b) (by omega) (by simpa) (by
    intro x hx hy h
    have move := next (-x) (by omega) (by omega) h
    rwa [show -(x + 1) = -x - 1 by omega])
  simpa using run

-- Each local write changes a single interval endpoint. On every branch of the interval
-- comparisons the symbols are constants; only linear inequalities remain.
local macro "atCells" : tactic => `(tactic|
  (simp only [ones, work, layout]; split_ifs <;> first | rfl | omega))
local macro "paint " h:term "," a:term "," b:term "," d:term : tactic => `(tactic|
  exact advance (a := $a) (b := $b) (d := $d) $h (by decide) (by rfl) (by atCells)
    (by first | rfl | (simp only [Move.displacement]; omega)) (by intro x; atCells))

private theorem walk {w q q' z z' s d} (h : Here w q z s) (live : q ≠ 1 ∧ q ≠ 2)
    (ins : M.transition q (s z) = (q', s z, d)) (pos : z + d.displacement = z') :
    Here w q' z' s := by
  apply advance h live ins rfl pos
  intro x; by_cases hx : x = z <;> simp [hx]

local macro "passCell " h:term "," d:term : tactic => `(tactic|
  exact walk (d := $d) $h (by decide) (by atCells)
    (by first | rfl | (simp only [Move.displacement]; omega)))

-- Copy exactly the `r` old cells between the cursor `i` and the fixed boundary `j`.
private theorem copyBlock {w : List Bool} (r : ℕ) {n i j k : ℤ} (hn : 0 ≤ n) (hi : n ≤ i)
    (len : i + r = j) (hk : j ≤ k) (h : Here w 4 i (layout n i j k k)) :
    Here w 4 j (layout n j j (k + r) (k + r)) := by
  induction r generalizing i k with
  | zero =>
    have eq : i = j := by omega
    subst j; simpa using h
  | succ r ih =>
    let nextTape := layout n (i + 1) j k k
    have mark : Here w 5 (i + 1) (layout n (i + 1) j k k) := by paint h, 3, 4, .right
    have edge := ascend (P := fun z => Here w 5 z nextTape) (b := k) (by omega) mark (by
      intro z hz hz' hzrun
      dsimp [nextTape] at hzrun ⊢
      passCell hzrun, .right)
    have append : Here w 6 (k - 1) (layout n (i + 1) j (k + 1) (k + 1)) := by
      dsimp [nextTape] at edge
      paint edge, 0, 5, .left
    have back := descend (P := fun z => Here w 6 z (layout n (i + 1) j (k + 1) (k + 1)))
      (b := i) (by omega) append (by intro z hz hz' hzrun; passCell hzrun, .left)
    have resume : Here w 4 (i + 1) (layout n (i + 1) j (k + 1) (k + 1)) := by
      passCell back, .right
    have finish := ih (i := i + 1) (k := k + 1) (by omega) (by omega) (by omega) resume
    simpa only [show k + 1 + r = k + (r + 1 : ℕ) by omega] using finish

private theorem restore {w n j k} (hn : 0 ≤ n) (hj : n ≤ j) (hk : j ≤ k)
    (h : Here w 4 j (layout n j j k k)) : Here w 3 (n - 1) (work n k) := by
  have endpos := ascend (P := fun z => Here w 4 z (layout n j j k k)) hk h
    (by intro z hz hz' hzrun; passCell hzrun, .right)
  have turn : Here w 3 (k - 1) (layout n j j k k) := by passCell endpos, .left
  have fresh := descend (P := fun z => Here w 3 z (layout n j j (z + 1) k))
    (a := k - 1) (b := j - 1) (by omega) (by simpa using turn) (by
      intro z hz hz' hzrun; paint hzrun, 5, 3, .left)
  have old := descend (P := fun z => Here w 3 z (layout n (z + 1) (z + 1) (z + 1) k))
    (a := j - 1) (b := n - 1) (by omega) (by simpa using fresh) (by
      intro z hz hz' hzrun; paint hzrun, 4, 3, .left)
  simpa using old

private theorem output {w : List Bool} (k : ℕ) (h : Here w 3 (-1) (work 0 k)) :
    Here w 1 0 (ones (k + 1)) := by
  have beginPass : Here w 8 0 (work 0 k) := by passCell h, .right
  have written := ascend (P := fun z => Here w 8 z (work z k)) (a := 0) (b := k) (by omega)
    beginPass (by intro z hz hz' hzrun; paint hzrun, 3, 2, .right)
  have bonus : Here w 9 ((k : ℤ) - 1) (ones (k + 1)) := by paint written, 0, 2, .left
  have home := descend (P := fun z => Here w 9 z (ones (k + 1))) (b := -1) (by omega) bonus
    (by intro z hz hz' hzrun; passCell hzrun, .left)
  passCell home, .right

private theorem rounds {w : List Bool} (n k : ℕ) (h : Here w 3 ((n : ℤ) - 1) (work n (n + k))) :
    Here w 1 0 (ones ((k + 1) * 2 ^ n : ℕ)) := by
  induction n generalizing k with
  | zero => simpa using output k (by simpa using h)
  | succ n ih =>
    have take : Here w 4 (n + 1) (layout n (n + 1) (n + 1 + k) (n + 1 + k) (n + 1 + k)) := by
      paint h, 2, 4, .right
    have copied := copyBlock k (by omega) (by omega) rfl (by omega) take
    have boundary := restore (by omega) (by omega) (by omega) copied
    have doubled : Here w 3 ((n : ℤ) - 1) (work n (n + (2 * k + 1 : ℕ))) := by
      convert boundary using 2
      omega
    have answer := ih (2 * k + 1) doubled
    rw [pow_succ, show 2 * k + 1 + 1 = (k + 1) * 2 by omega] at *
    simpa only [Nat.mul_assoc, Nat.mul_comm 2 (2 ^ n)] using answer

private theorem initialTape (n : ℕ) : (initial M (List.replicate n true)).tape = ones n := by
  funext z
  by_cases hz : z < 0
  · simp [initial, ones, work, layout, hz, not_le.mpr hz]
  · by_cases hi : z < n
    · simp [initial, ones, work, layout, hz, hi, le_of_not_gt hz, List.getElem?_replicate,
        show z.toNat < n by omega, inputSymbol]
    · simp [initial, ones, work, layout, hz, hi, le_of_not_gt hz, List.getElem?_replicate,
        show ¬z.toNat < n by omega]

/-- **Exact unary exponentiation on one tape.** On `n` one bits this machine accepts with its head
at cell zero. Its entire tape then matches the blank-padded unary word of length `2 ^ n`; in
particular an empty input produces one bit, not an empty word.

Source: Jeff Erickson, *Models of Computation*, 28 December 2018, Lecture 6 (Fall 2016),
Exercise 2(c), p. 16 (PDF p. 117),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise requests unary-to-unary exponentiation on the standard semi-infinite tape. Exact
blank-padded output, the final head position and the empty-input case for the machine defined
here are proved here. -/
theorem unaryPowerWriter_correct (n : ℕ) :
    ∃ t, run unaryPowerWriter (List.replicate n true) t =
      {initial unaryPowerWriter (List.replicate (2 ^ n) true) with state := 1} := by
  let w := List.replicate n true
  have start : Here w 0 0 (ones n) := ⟨0, by
    change Configuration.mk (M := M) 0 0 (initial M w).tape = _
    rw [initialTape]⟩
  have edge := ascend (P := fun z => Here w 0 z (ones n)) (b := n) (by omega) start
    (by intro z hz hz' hzrun; passCell hzrun, .right)
  have beginRound : Here w 3 ((n : ℤ) - 1) (ones n) := by passCell edge, .left
  obtain ⟨t, ht⟩ := rounds n 0 (by simpa using beginRound)
  refine ⟨t, ?_⟩
  rw [ht]
  simp only [zero_add, one_mul]
  rw [← initialTape]
  rfl

end CSLibExt.Computability.OneTapeMachine
