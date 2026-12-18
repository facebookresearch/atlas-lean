/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.JosephusFunction
public import MathlibExt.Combinatorics.MaximumNimJosephus
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.SplitIfs
import MathlibExt.Combinatorics.MaximumNimFloorDecomposition
import MathlibExt.Combinatorics.MaximumNimFloorIterate

/-!
# Josephus elimination positions and Maximum Nim

The number of people remaining after a given person is removed in the Josephus process is
a Grundy number for floor-rule Maximum Nim. The proof compares the first pass around the circle
with the quotient and remainder reductions of the Grundy value.

## Reference

Shoei Takahashi, Hikaru Manabe, and Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
INTEGERS 24 (2024), Article G5, Theorem 2, pp. 7–10
(<https://math.colgate.edu/~integers/yg5/yg5.pdf>).
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Fuel-bounded Josephus simulation.** For natural numbers $k$ and $s$ (the starting
position), a fuel $f$ and a list $c$ of natural numbers (the current circle), the simulation
returns the empty list when $f = 0$ or $c$ is empty. Otherwise, with $L$ the length of $c$ and
$i = (s + k - 1) \bmod L$, where the subtraction is truncated at $0$, it returns the entry of
$c$ at zero-based position $i$ followed by the result of the simulation with the same $k$,
starting position $i$ and fuel $f - 1$ on the list obtained from $c$ by deleting the entry at
position $i$.

Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Section 3 (Josephus problem). -/
public def josephusEliminationOrderAux (k start : ℕ) : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, circle =>
      let i := (start + k - 1) % circle.length
      circle.getD i 0 :: josephusEliminationOrderAux k i fuel (circle.eraseIdx i)

/-- **Josephus elimination order.** For natural numbers $k$ and $n$, place $1, \dots, n$ in
order on a circle and repeatedly remove one entry. When $L$ entries remain and the current
position is $s$ (zero-based, initially $s = 0$), the entry at zero-based position
$i = (s + k - 1) \bmod L$ is removed, where the subtraction is truncated at $0$, and $i$ becomes
the current position, so the next count starts at the entry after the removed one. The
Josephus elimination order with step $k$ on the circle $1, \dots, n$ is the list of all $n$
entries in the order of their removal.

For $k \ge 1$ this is the classical process that removes every $k$-th remaining entry; the last
entry of the list is the survivor.

Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Section 3 (Josephus problem). -/
public def josephusEliminationOrder (k n : ℕ) : List ℕ :=
  josephusEliminationOrderAux k 0 n (List.range' 1 n)

/-- **Josephus elimination order for ten people and step three.** The Josephus elimination order
with step $3$ on the circle $1, \dots, 10$ is $3, 6, 9, 2, 7, 1, 8, 5, 10, 4$: the entries are
removed in the order $3, 6, 9, 2, 7, 1, 8, 5, 10$, and the survivor $4$ comes last.

Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Section 3 (Josephus problem example). -/
public theorem josephusEliminationOrder_three_ten :
    josephusEliminationOrder 3 10 = [3, 6, 9, 2, 7, 1, 8, 5, 10, 4] := by
  decide

/-- **Josephus elimination order for three people and step two.** The Josephus elimination
order with step $2$ on the circle $1, 2, 3$ is $2, 1, 3$: the entry $2$ is removed first, then
the entry $1$, and the survivor $3$ comes last.

Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Section 3 (characteristic values). -/
public theorem josephusEliminationOrder_two_three :
    josephusEliminationOrder 2 3 = [2, 1, 3] := by
  decide

/-- One step of the simulation on a nonempty circle: it records the entry at zero-based
index `(start + k - 1) % circle.length`, erases it, and restarts from that index. This
private unfolding lemma introduces no deviation.
Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Section 3 (Josephus problem). -/
private theorem josephusEliminationOrderAux_succ (k s fuel : ℕ) (c : List ℕ) (hc : c ≠ []) :
    josephusEliminationOrderAux k s (fuel + 1) c = c.getD ((s + k - 1) % c.length) 0 ::
      josephusEliminationOrderAux k ((s + k - 1) % c.length) fuel
        (c.eraseIdx ((s + k - 1) % c.length)) := by
  cases c with
  | nil => exact absurd rfl hc
  | cons x xs => rfl

/-- With at least one unit of fuel per entry, the simulation from any start lists each
entry of the circle exactly once: its length is the circle's length and it is a
permutation of the circle. This private generalization introduces no deviation.
Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Section 3 (Josephus problem). -/
private theorem josephusEliminationOrderAux_length_perm (k : ℕ) :
    ∀ fuel s (c : List ℕ), c.length ≤ fuel →
      (josephusEliminationOrderAux k s fuel c).length = c.length ∧
        List.Perm (josephusEliminationOrderAux k s fuel c) c := by
  intro fuel
  induction fuel with
  | zero =>
    intro s c hc
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hc)]
    exact ⟨rfl, List.Perm.refl _⟩
  | succ fuel ih =>
    intro s c hc
    by_cases hne : c = []
    · subst hne
      exact ⟨rfl, List.Perm.refl _⟩
    · rw [josephusEliminationOrderAux_succ k s fuel _ hne]
      have hi : (s + k - 1) % c.length < c.length :=
        Nat.mod_lt _ (List.length_pos_of_ne_nil hne)
      have hlen : (c.eraseIdx ((s + k - 1) % c.length)).length = c.length - 1 := by
        rw [List.length_eraseIdx]
        split <;> omega
      obtain ⟨h1, h2⟩ := ih ((s + k - 1) % c.length) (c.eraseIdx ((s + k - 1) % c.length))
        (by omega)
      refine ⟨by rw [List.length_cons, h1, hlen]; omega, ?_⟩
      rw [← List.getElem_eq_getD (h := hi) 0]
      exact (h2.cons _).trans (List.getElem_cons_eraseIdx_perm hi)

/-- For every `k`, the one-based survivor of a positive circle `1, ..., M+1` lies in
`[1, M+1]`; unlike `josephus_range` this needs no `2 ≤ k`. Private, with no deviation.
Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Section 3 (Josephus problem). -/
private theorem josephus_succ_pos_le (k M : ℕ) :
    1 ≤ josephus k (M + 1) ∧ josephus k (M + 1) ≤ M + 1 := by
  have h : (josephus k M + k - 1) % (M + 1) < M + 1 := Nat.mod_lt _ (by omega)
  simp only [josephus]
  omega

/-- For `k ≥ 1`, the last entry recorded by the simulation on a circle `c` of length
`M+1`, started at index `s`, is the entry at zero-based index
`(s + josephus k (M+1) - 1) % (M+1)`. The inductive step uses that erasing index `i`
shifts every later index down by one. Private generalization, no deviation.
Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Section 3 (Josephus problem). -/
private theorem josephusEliminationOrderAux_getLast? (k : ℕ) (hk : 1 ≤ k) :
    ∀ M s (c : List ℕ), c.length = M + 1 →
      (josephusEliminationOrderAux k s (M + 1) c).getLast? =
        c[(s + josephus k (M + 1) - 1) % (M + 1)]? := by
  intro M
  induction M with
  | zero =>
    intro s c hc
    match c, hc with
    | [x], _ => simp [josephusEliminationOrderAux, Nat.mod_one]
  | succ M ih =>
    intro s c hc
    have hne : c ≠ [] := by
      rintro rfl
      simp at hc
    rw [josephusEliminationOrderAux_succ k s (M + 1) c hne, List.getLast?_cons, hc]
    have hi : (s + k - 1) % (M + 2) < M + 2 := Nat.mod_lt _ (by omega)
    have hlen : (c.eraseIdx ((s + k - 1) % (M + 2))).length = M + 1 := by
      rw [List.length_eraseIdx]
      split <;> omega
    rw [ih _ _ hlen, List.getElem?_eraseIdx]
    obtain ⟨ha1, ha2⟩ := josephus_succ_pos_le k M
    have hjos : josephus k (M + 1 + 1) = (josephus k (M + 1) + k - 1) % (M + 2) + 1 := rfl
    rw [hjos]
    generalize josephus k (M + 1) = a at ha1 ha2
    generalize hi_def : (s + k - 1) % (M + 2) = i at hi
    have ht : (s + ((a + k - 1) % (M + 2) + 1) - 1) % (M + 2) = (i + a) % (M + 2) := by
      rw [show s + ((a + k - 1) % (M + 2) + 1) - 1 = s + (a + k - 1) % (M + 2) by omega,
        Nat.add_mod_mod, show s + (a + k - 1) = (s + k - 1) + a by omega, Nat.add_mod,
        hi_def, Nat.add_mod_mod]
    rw [ht]
    have hidx : (if (i + a - 1) % (M + 1) < i then (i + a - 1) % (M + 1)
        else (i + a - 1) % (M + 1) + 1) = (i + a) % (M + 2) := by
      by_cases hsmall : i + a ≤ M + 1
      · rw [Nat.mod_eq_of_lt (show i + a - 1 < M + 1 by omega),
          Nat.mod_eq_of_lt (show i + a < M + 2 by omega)]
        split <;> omega
      · rw [Nat.mod_eq_sub_mod (show M + 1 ≤ i + a - 1 by omega),
          Nat.mod_eq_of_lt (show i + a - 1 - (M + 1) < M + 1 by omega),
          Nat.mod_eq_sub_mod (show M + 2 ≤ i + a by omega),
          Nat.mod_eq_of_lt (show i + a - (M + 2) < M + 2 by omega)]
        split <;> omega
    have hsel : (if (i + a - 1) % (M + 1) < i then c[(i + a - 1) % (M + 1)]?
        else c[(i + a - 1) % (M + 1) + 1]?) = c[(i + a) % (M + 2)]? := by
      rw [← hidx]
      split_ifs <;> rfl
    rw [hsel, List.getElem?_eq_getElem (by rw [hc]; exact Nat.mod_lt _ (by omega))]
    rfl

/-- **Length of the Josephus elimination order.** For all natural numbers $k$ and $n$, the
Josephus elimination order with step $k$ on the circle $1, \dots, n$ has exactly $n$ entries.

Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Section 3 (Josephus problem). -/
public theorem josephusEliminationOrder_length (k n : ℕ) :
    (josephusEliminationOrder k n).length = n := by
  simpa [josephusEliminationOrder] using
    (josephusEliminationOrderAux_length_perm k n 0 (List.range' 1 n) (by simp)).1

/-- **The Josephus elimination order is a permutation of the circle.** For all natural numbers
$k$ and $n$, the Josephus elimination order with step $k$ on the circle $1, \dots, n$ is a
permutation of the list $1, 2, \dots, n$; in particular, each of $1, \dots, n$ occurs in it
exactly once.

Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Section 3 (Josephus problem). -/
public theorem josephusEliminationOrder_perm (k n : ℕ) :
    List.Perm (josephusEliminationOrder k n) (List.range' 1 n) :=
  (josephusEliminationOrderAux_length_perm k n 0 (List.range' 1 n) (by simp)).2

/-- **The survivor is the last entry of the Josephus elimination order.** For natural numbers
$k \ge 1$ and $n \ge 1$, the Josephus elimination order with step $k$ on the circle
$1, \dots, n$ is nonempty and its last entry is $J_k(n)$, the value at $n$ of the Josephus
function for elimination step $k$.

Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Section 3 (Josephus problem). -/
public theorem josephusEliminationOrder_getLast? (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (josephusEliminationOrder k n).getLast? = some (josephus k n) := by
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 1 := ⟨n - 1, by omega⟩
  obtain ⟨ha1, ha2⟩ := josephus_succ_pos_le k M
  unfold josephusEliminationOrder
  rw [josephusEliminationOrderAux_getLast? k hk M 0 _ List.length_range', Nat.zero_add,
    Nat.mod_eq_of_lt (by omega), List.getElem?_range' (by omega)]
  congr 1
  omega

-- The splitting point is valid even when the part after the selected entry is empty.
private theorem rangeSplit (a len i : ℕ) (hi : i < len) :
    List.range' a len = List.range' a i ++ (a + i) :: List.range' (a + i + 1) (len - i - 1) := by
  conv_lhs => rw [show len = i + (len - i - 1 + 1) by omega]
  rw [← List.range'_append, Nat.one_mul, List.range'_succ]

-- Splitting before the recorded entry also describes the next current circle.
private theorem rotateAfterErase (c : List ℕ) (i : ℕ) (hi : i < c.length) :
    c.rotate i = c.getD i 0 :: (c.eraseIdx i).rotate i := by
  have hlen : (c.take i).length = i := by simp [Nat.min_eq_left hi.le]
  have hrotate : (c.take i ++ c.drop (i + 1)).rotate i =
      c.drop (i + 1) ++ c.take i := by
    simpa only [hlen] using List.rotate_append_length_eq (c.take i) (c.drop (i + 1))
  rw [List.rotate_eq_drop_append_take hi.le, List.eraseIdx_eq_take_drop_succ, hrotate]
  have hsplit : c.drop i = c.getD i 0 :: c.drop (i + 1) := by
    rw [← List.getElem_eq_getD (h := hi)]
    exact List.drop_eq_getElem_cons hi
  rw [hsplit, List.cons_append]

-- Moving the starting point to the head of the list does not change the run.
private theorem auxRotate (k : ℕ) (hk : 1 ≤ k) (fuel s : ℕ) (c : List ℕ) :
    josephusEliminationOrderAux k s fuel c = josephusEliminationOrderAux k 0 fuel (c.rotate s) := by
  induction fuel generalizing s c with
  | zero => rfl
  | succ fuel ih =>
    by_cases hc : c = []
    · subst c
      simp [josephusEliminationOrderAux]
    let i := (s + k - 1) % c.length
    let j := (k - 1) % c.length
    have hp := List.length_pos_of_ne_nil hc
    have hj : j < (c.rotate s).length := by simpa using Nat.mod_lt (k - 1) hp
    have hi : i < c.length := Nat.mod_lt _ hp
    have hrot : (c.rotate s).rotate j = c.rotate i := by
      rw [List.rotate_rotate]
      conv_rhs => rw [show i = (s + (k - 1)) % c.length by
        dsimp [i]; congr 1; omega, List.rotate_mod]
      rw [← List.rotate_mod c (s + j), show (s + j) % c.length = (s + (k - 1)) % c.length
        from Nat.add_mod_mod _ _ _, List.rotate_mod]
    have hcons := (rotateAfterErase _ _ hi).symm.trans (hrot.symm.trans
      (rotateAfterErase _ _ hj))
    obtain ⟨hhead, htail⟩ := List.cons.inj hcons
    rw [josephusEliminationOrderAux_succ k s fuel c hc,
      josephusEliminationOrderAux_succ k 0 fuel (c.rotate s) (by simpa using hc),
      List.length_rotate, Nat.zero_add]
    change _ :: josephusEliminationOrderAux k i fuel (c.eraseIdx i) =
      _ :: josephusEliminationOrderAux k j fuel ((c.rotate s).eraseIdx j)
    rw [ih i, ih j, hhead, htail]

private theorem auxMap (k fuel s : ℕ) (f : ℕ → ℕ) (c : List ℕ) :
    josephusEliminationOrderAux k s fuel (c.map f) =
      (josephusEliminationOrderAux k s fuel c).map f := by
  induction fuel generalizing s c with
  | zero => rfl
  | succ fuel ih =>
    by_cases hc : c = []
    · subst c
      rfl
    have hi := Nat.mod_lt (s + k - 1) (List.length_pos_of_ne_nil hc)
    rw [josephusEliminationOrderAux_succ k s fuel (c.map f) (by simpa using hc),
      josephusEliminationOrderAux_succ k s fuel c hc, List.length_map, List.eraseIdx_map,
      ih, List.map_cons, ← List.getElem_eq_getD (h := hi),
      ← List.getElem_eq_getD (h := by simpa using hi), List.getElem_map]

-- The prefix consists of `j` blocks of length `k - 1`, with every multiple of `k` omitted.
private def unmarked (k : ℕ) : ℕ → List ℕ
  | 0 => []
  | j + 1 => unmarked k j ++ List.range' (k * j + 1) (k - 1)

private theorem length_unmarked (k j : ℕ) : (unmarked k j).length = j * (k - 1) := by
  induction j with
  | zero => simp [unmarked]
  | succ j ih => simp [unmarked, ih, Nat.succ_mul]

/-- One simulation step on `a ++ x :: b` whose selected index `(s + k - 1) % (a ++ x :: b).length`
is `a.length`: it records `x`, erases it, and continues from index `a.length` on `a ++ b`. -/
private theorem auxStepAtPivot (k s fuel : ℕ) (a b : List ℕ) (x : ℕ)
    (hidx : (s + k - 1) % (a ++ x :: b).length = a.length) :
    josephusEliminationOrderAux k s (fuel + 1) (a ++ x :: b) =
      x :: josephusEliminationOrderAux k a.length fuel (a ++ b) := by
  rw [josephusEliminationOrderAux_succ _ _ _ _ (by simp), hidx]
  simp [List.eraseIdx_append]

-- After `j` removals in the first pass, the current index is the length of the kept prefix.
private theorem firstPass (k n : ℕ) (hk : 2 ≤ k) (j : ℕ) (hj : k * j ≤ n) :
    josephusEliminationOrder k n = List.range' k j k ++
      josephusEliminationOrderAux k (unmarked k j).length (n - j)
        (unmarked k j ++ List.range' (k * j + 1) (n - k * j)) := by
  induction j with
  | zero => simp [unmarked, josephusEliminationOrder]
  | succ j ih =>
    have hj' : k * j ≤ n := by rw [Nat.mul_succ] at hj; omega
    have hsplit : List.range' (k * j + 1) (n - k * j) =
        List.range' (k * j + 1) (k - 1) ++
          (k * (j + 1)) :: List.range' (k * (j + 1) + 1) (n - k * (j + 1)) := by
      rw [rangeSplit _ _ (k - 1) (by rw [Nat.mul_succ] at hj; omega)]
      simp only [Nat.mul_succ]
      have hlabel : k * j + 1 + (k - 1) = k * j + k := by omega
      rw [hlabel, show n - k * j - (k - 1) - 1 = n - (k * j + k) by omega]
    have hjn : j + 1 ≤ n := (Nat.le_mul_of_pos_left _ (by omega)).trans hj
    have hlen : (unmarked k j).length + k - 1 = (unmarked k (j + 1)).length := by
      simp only [unmarked, List.length_append, List.length_range']
      omega
    rw [ih hj', hsplit, ← List.append_assoc, ← unmarked,
      show n - j = (n - (j + 1)) + 1 by omega,
      auxStepAtPivot k _ (n - (j + 1)) (unmarked k (j + 1)) _ (k * (j + 1))
        (by rw [hlen, Nat.mod_eq_of_lt (by simp)])]
    have hmarkers : List.range' k (j + 1) k = List.range' k j k ++ [k * (j + 1)] := by
      rw [← List.range'_append (n := 1), List.range'_succ, List.range'_zero, Nat.mul_succ,
        Nat.add_comm k (k * j)]
    rw [hmarkers, List.append_assoc]
    rfl

private theorem getDAppendLeft (a b : List ℕ) (i : ℕ) (hi : i < a.length) :
    (a ++ b).getD i 0 = a.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getDAppendRight (a b : List ℕ) (i : ℕ) (hi : a.length ≤ i) :
    (a ++ b).getD i 0 = b.getD (i - a.length) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private theorem rangeGetD (s n i : ℕ) (hi : i < n) :
    (List.range' s n).getD i 0 = s + i := by
  rw [← List.getElem_eq_getD (h := by simpa using hi), List.getElem_range', Nat.one_mul]

private theorem orderNodup (k n : ℕ) : (josephusEliminationOrder k n).Nodup :=
  (josephusEliminationOrder_perm k n).nodup_iff.mpr (List.nodup_range' 1)

-- Index the same run after numbering the current circle from `1` again.
-- No global injectivity of the numbering map is needed: the full order is already nodup.
private theorem tailTransport (k n m p : ℕ) (front c : List ℕ)
    (ho : josephusEliminationOrder k n =
      front ++ josephusEliminationOrderAux k 0 c.length c)
    (hp : 1 ≤ p) (hpc : p ≤ c.length) (hc : c.getD (p - 1) 0 = m) :
    (josephusEliminationOrder k n).idxOf m =
      front.length + (josephusEliminationOrder k c.length).idxOf p := by
  let relabel := fun r : ℕ => c.getD (r - 1) 0
  have hmap : c = (List.range' 1 c.length).map relabel := by
    apply List.ext_getElem (by simp)
    intro i hi _
    rw [List.getElem_map, List.getElem_range']
    have he : 1 + 1 * i - 1 = i := by omega
    rw [show relabel (1 + 1 * i) = c.getD i 0 by simp only [relabel, he]]
    exact List.getElem_eq_getD (h := hi) 0
  have haux : josephusEliminationOrderAux k 0 c.length c =
      (josephusEliminationOrder k c.length).map relabel := by
    conv_lhs => arg 4; rw [hmap]
    exact auxMap k _ 0 relabel _
  rw [haux] at ho
  let small := josephusEliminationOrder k c.length
  let i := small.idxOf p
  have hmem : p ∈ small := by
    apply (josephusEliminationOrder_perm k c.length).mem_iff.mpr
    exact List.mem_range'.mpr ⟨p - 1, by omega, by simp; omega⟩
  have hi : i < small.length := List.idxOf_lt_length_iff.mpr hmem
  let l := front ++ small.map relabel
  change josephusEliminationOrder k n = l at ho
  have hl : front.length + i < l.length := by simp [l, hi]
  have ha : front.length ≤ front.length + i := Nat.le_add_right _ _
  have hget : l[front.length + i] = m := by
    change (front ++ small.map relabel)[front.length + i] = m
    rw [List.getElem_append_right ha]
    simp only [Nat.add_sub_cancel_left, List.getElem_map]
    rw [show small[i] = p from List.getElem_idxOf hi]
    exact hc
  rw [ho, ← hget]
  exact (ho ▸ orderNodup k n).idxOf_getElem _ hl

-- Read a survivor in the `q`-th kept block, at zero-based offset `r`.
private theorem unmarkedGet (k j q r : ℕ) (hq : q < j) (hr : r < k - 1) :
    (unmarked k j).getD (q * (k - 1) + r) 0 = k * q + 1 + r := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [unmarked]
    by_cases hqj : q < j
    · have hmul := Nat.mul_le_mul_right (k - 1) hqj
      rw [Nat.succ_mul] at hmul
      rw [getDAppendLeft _ _ _ (by rw [length_unmarked]; omega)]
      exact ih hqj
    · have he : q = j := by omega
      subst q
      rw [getDAppendRight _ _ _ (by simp [length_unmarked]), length_unmarked,
        Nat.add_sub_cancel_left, rangeGetD _ _ _ hr]

private theorem unmarkedRank (k t m : ℕ) (hk : 2 ≤ k) (hmt : m ≤ k * t)
    (hd : ¬ k ∣ m) :
    (unmarked k t).getD (m - m / k - 1) 0 = m ∧ m - m / k - 1 < (unmarked k t).length := by
  let q := m / k
  let r := m % k
  have hr : r < k := Nat.mod_lt _ (by omega)
  have hr0 : 0 < r := Nat.pos_of_ne_zero (fun h => hd (Nat.dvd_iff_mod_eq_zero.mpr h))
  have hm : k * q + r = m := Nat.div_add_mod m k
  have hq : q < t := by
    by_contra! hn
    have := Nat.mul_le_mul_left k hn
    omega
  have hmul : q * (k - 1) = k * q - q := by rw [Nat.mul_sub, Nat.mul_one, Nat.mul_comm q k]
  have hle : q ≤ k * q := Nat.le_mul_of_pos_left _ (by omega)
  have he : m - q - 1 = q * (k - 1) + (r - 1) := by omega
  change (unmarked k t).getD (m - q - 1) 0 = m ∧ m - q - 1 < _
  rw [he, unmarkedGet _ _ _ _ hq (by omega), length_unmarked]
  have hbound := Nat.mul_le_mul_right (k - 1) hq
  rw [Nat.succ_mul] at hbound
  omega

-- The circle after the first removal starts with the suffix following the selected label.
private theorem firstRemoval (k n h : ℕ) (hk : 1 ≤ k) (hn : 0 < n)
    (hh : (k - 1) % n + 1 = h) :
    josephusEliminationOrder k n = [h] ++ josephusEliminationOrderAux k 0 (n - 1)
      (List.range' (h + 1) (n - h) ++ List.range' 1 (h - 1)) := by
  let i := (k - 1) % n
  have hi : i < n := Nat.mod_lt _ hn
  have he : i = h - 1 := by change i + 1 = h at hh; omega
  have hr : List.range' 1 n = List.range' 1 i ++ h :: List.range' (h + 1) (n - h) := by
    rw [rangeSplit _ _ _ hi]
    have h' : 1 + i = h := by omega
    rw [h', show n - i - 1 = n - h by omega]
  unfold josephusEliminationOrder
  rw [hr]
  conv_lhs => arg 3; rw [show n = (n - 1) + 1 by omega]
  rw [auxStepAtPivot k 0 (n - 1) (List.range' 1 i) (List.range' (h + 1) (n - h)) h
    (by rw [← hr]; simp [i]), List.length_range', auxRotate k hk]
  have hrot : (List.range' 1 i ++ List.range' (h + 1) (n - h)).rotate i =
      List.range' (h + 1) (n - h) ++ List.range' 1 i := by
    simpa only [List.length_range'] using
      List.rotate_append_length_eq (List.range' 1 i) (List.range' (h + 1) (n - h))
  rw [hrot, he]
  rfl

-- Complete the first pass by putting its untouched suffix first.
private theorem firstPassRotated (k n t u : ℕ) (hk : 2 ≤ k) (hn : n = k * t + u) :
    josephusEliminationOrder k n = List.range' k t k ++ josephusEliminationOrderAux k 0 (n - t)
      (List.range' (k * t + 1) u ++ unmarked k t) := by
  have hkt : k * t ≤ n := by omega
  rw [firstPass k n hk t hkt, auxRotate k (by omega), List.rotate_append_length_eq,
    show n - k * t = u by omega]

private theorem length_afterPass (k n t u : ℕ) (hk : 2 ≤ k) (hn : n = k * t + u) :
    (List.range' (k * t + 1) u ++ unmarked k t).length = n - t := by
  have ht : t ≤ k * t := Nat.le_mul_of_pos_left _ (by omega)
  rw [List.length_append, List.length_range', length_unmarked, Nat.mul_sub, Nat.mul_one,
    Nat.mul_comm t k]
  omega

private theorem markerIndex (k n t i : ℕ) (hk : 2 ≤ k) (hn : k * t ≤ n)
    (hi : 1 ≤ i) (hit : i ≤ t) : (josephusEliminationOrder k n).idxOf (k * i) = i - 1 := by
  rw [firstPass k n hk t hn]
  have hj : i - 1 < (List.range' k t k).length := by simp; omega
  have hget : (List.range' k t k)[i - 1] = k * i := by
    rw [List.getElem_range', show k * i = k * (i - 1 + 1) by congr 1; omega,
      Nat.mul_add, Nat.mul_one, Nat.add_comm]
  rw [List.idxOf_append_of_mem (List.mem_range'.mpr ⟨i - 1, by omega, hget.symm.trans
    (List.getElem_range' hj)⟩), ← hget]
  exact (List.nodup_range' k (by omega)).idxOf_getElem _ hj

private theorem grundyMultiple (k a : ℕ) (hk : 2 ≤ k) (ha : 0 < a) :
    maximumNimGrundy (· / k) (a * k) = a := by
  rw [maximumNimGrundy_div_eq_of_dvd k _ hk (Nat.mul_pos ha (by omega)) (Nat.dvd_mul_left k a),
    Nat.mul_div_cancel a (by omega)]

/-- If the Josephus order with step `k` on `1, ..., n` is `front` followed by the run from index
`0` with fuel `n'` on a circle `c` of length `n'`, and `m` is the entry of `c` at one-based
position `p` with `1 ≤ p ≤ n'`, then as many entries follow `m` in the order on `1, ..., n` as
follow `p` in the order on `1, ..., n'`. -/
private theorem positionOfTail (k n n' m p : ℕ) (front c : List ℕ) (hc' : c.length = n')
    (ho : josephusEliminationOrder k n = front ++ josephusEliminationOrderAux k 0 n' c)
    (hp : 1 ≤ p) (hpc : p ≤ n') (hc : c.getD (p - 1) 0 = m) :
    n - ((josephusEliminationOrder k n).idxOf m + 1) =
      n' - ((josephusEliminationOrder k n').idxOf p + 1) := by
  subst hc'
  rw [tailTransport k n m p front c ho hp hpc hc, ← josephusEliminationOrder_length k n, ho,
    List.length_append, (josephusEliminationOrderAux_length_perm k c.length 0 c le_rfl).1]
  omega

/-- **Josephus elimination positions as Maximum Nim Grundy numbers.** Let $k \ge 2$ and
$1 \le m \le n$. Write $o_n(m)$ for the position, counting from $1$, at which $m$ appears in the
Josephus elimination order of the circle $1, \dots, n$ in which every $k$-th person is removed
and the survivor is listed last, and write $G$ for the Grundy number of Maximum Nim with rule
function $f(y) = \lfloor y/k \rfloor$. Then $n - o_n(m) = G(nk - m)$.

Source: Shoei Takahashi, Hikaru Manabe, Ryohei Miyadera, *Maximum Nim and the Josephus Problem*,
        INTEGERS 24 (2024), Article G5, Theorem 2 (`integers-2024-G5-thm-2`). -/
public theorem josephus_position_complement_eq_maximumNimGrundy (k n m : ℕ)
    (hk : 2 ≤ k) (hm : 1 ≤ m) (hmn : m ≤ n) :
    n - ((josephusEliminationOrder k n).idxOf m + 1) =
      maximumNimGrundy (· / k) (n * k - m) := by
  induction n using Nat.strong_induction_on generalizing m
  rename_i n ih
  by_cases hn : n = 1
  · have hm' : m = 1 := by omega
    subst n
    subst m
    have horder : josephusEliminationOrder k 1 = [1] := by
      simp [josephusEliminationOrder, josephusEliminationOrderAux, Nat.mod_one]
    simp [horder, maximumNimGrundy_sub_eq_zero k 1 hk le_rfl (by omega)]
  by_cases hkn : k ≤ n
  · -- First pass: remove the multiples of `k`, then relabel the remaining circle.
    let t := n / k
    let u := n % k
    have hdecomp : n = k * t + u := (Nat.div_add_mod n k).symm
    have ht : 1 ≤ t := Nat.div_pos hkn (by omega)
    have hu : u < k := Nat.mod_lt _ (by omega)
    have hkt : k * t ≤ n := by omega
    have htlt : t < n := by
      have := Nat.mul_le_mul_right t hk
      simp only [Nat.two_mul] at this
      omega
    by_cases hd : k ∣ m
    · obtain ⟨i, rfl⟩ := hd
      have hi : 1 ≤ i := by cases i <;> simp_all
      have hit : i ≤ t := by
        by_contra! hit
        have := Nat.mul_le_mul_left k hit
        rw [Nat.mul_succ] at this
        omega
      rw [markerIndex k n t i hk hkt hi hit, Nat.sub_add_cancel hi,
        show n * k - k * i = (n - i) * k by rw [Nat.sub_mul, Nat.mul_comm k i],
        grundyMultiple k _ hk (by omega)]
    let c := List.range' (k * t + 1) u ++ unmarked k t
    have hlen : c.length = n - t := length_afterPass k n t u hk hdecomp
    let p := if k * t < m then m - k * t else u + m - m / k
    have htransfer : 1 ≤ p ∧ p ≤ c.length ∧ c.getD (p - 1) 0 = m := by
      by_cases hmt : k * t < m
      · have hp : p = m - k * t := ite_eq_left hmt
        have hpu : p ≤ u := by omega
        have hpc : u ≤ c.length := by simp [c]
        refine ⟨by omega, hpu.trans hpc, ?_⟩
        dsimp [c]
        rw [getDAppendLeft _ _ _ (by rw [List.length_range']; omega),
          rangeGetD _ _ _ (by omega)]
        omega
      · obtain ⟨hget, hbound⟩ := unmarkedRank k t m hk (by omega) hd
        have hq := Nat.div_le_self m k
        have hpos : m / k < m := Nat.div_lt_self (by omega) (by omega)
        have hp : p = u + (m - m / k) := by dsimp [p]; rw [ite_eq_right hmt]; omega
        have hlen' : c.length = u + (unmarked k t).length := by simp [c]
        refine ⟨by omega, by omega, ?_⟩
        dsimp [c]
        rw [getDAppendRight _ _ _ (by rw [List.length_range']; omega), List.length_range',
          show p - 1 - u = m - m / k - 1 by omega, hget]
    obtain ⟨hp, hpc, hget⟩ := htransfer
    rw [positionOfTail k n (n - t) m p (List.range' k t k) c hlen
      (firstPassRotated k n t u hk hdecomp) hp (by omega) hget,
      ih (n - t) (by omega) p hp (by omega)]
    by_cases hmt : k * t < m
    · have hp' : p = m - k * t := ite_eq_left hmt
      have : (n - t) * k - p = n * k - m := by
        rw [Nat.sub_mul, Nat.mul_comm t k]
        omega
      rw [this]
    · rw [show p = u + m - m / k from ite_eq_right hmt]
      exact (maximumNimGrundy_mul_sub_eq_decomposition k n t u m hk ht hdecomp
        (by omega) hm hmn hd).symm
  · -- A step longer than the whole circle selects its positive residue modulo `n`.
    let t := (k - 1) / n
    let h := (k - 1) % n + 1
    have hdecomp : k = n * t + h := by
      have he := Nat.div_add_mod (k - 1) n
      dsimp [t, h]
      omega
    have ht : 1 ≤ t := Nat.div_pos (by omega) (by omega)
    have hh : 1 ≤ h := by dsimp [h]; omega
    have hhn : h ≤ n := Nat.mod_lt _ (by omega)
    have hnk : k ≤ n * k := Nat.le_mul_of_pos_left _ (by omega)
    have hbalance : n * (k - t) = (n - 1) * k + h := by
      rw [Nat.mul_sub, Nat.sub_mul, Nat.one_mul]
      omega
    let c := List.range' (h + 1) (n - h) ++ List.range' 1 (h - 1)
    have hlen : c.length = n - 1 := by simp [c]; omega
    have horder := firstRemoval k n h (by omega) (by omega) rfl
    have hfloor := maximumNimGrundy_mul_sub_eq_iterate_F k n t h m ht hh hdecomp hhn hm hmn
    have hG := hfloor.1.trans hfloor.2
    by_cases he : m = h
    · subst m
      have hidx : (josephusEliminationOrder k n).idxOf h = 0 := by simp [horder]
      rw [hidx, Nat.zero_add, hG, hbalance, Nat.add_sub_cancel,
        grundyMultiple k _ hk (by omega)]
    let p := if h < m then m - h else n - h + m
    have htransfer : 1 ≤ p ∧ p ≤ c.length ∧ c.getD (p - 1) 0 = m := by
      by_cases hhm : h < m
      · have hp : p = m - h := ite_eq_left hhm
        refine ⟨by omega, by omega, ?_⟩
        dsimp [c]
        rw [getDAppendLeft _ _ _ (by rw [List.length_range']; omega), rangeGetD _ _ _ (by omega)]
        omega
      · have hp : p = n - h + m := ite_eq_right hhm
        refine ⟨by omega, by omega, ?_⟩
        dsimp [c]
        rw [getDAppendRight _ _ _ (by rw [List.length_range']; omega), List.length_range',
          rangeGetD _ _ _ (by omega)]
        omega
    obtain ⟨hp, hpc, hget⟩ := htransfer
    rw [positionOfTail k n (n - 1) m p [h] c hlen horder hp (by omega) hget,
      ih (n - 1) (by omega) p hp (by omega)]
    by_cases hhm : h < m
    · have hp' : p = m - h := ite_eq_left hhm
      rw [hG, hbalance, show (n - 1) * k + h - m = (n - 1) * k - p by omega]
    · have hnext := maximumNimGrundy_mul_sub_eq_succ_iterate_F k n t h m ht hh
        hdecomp hhn hm (by omega)
      rw [show p = n - h + m from ite_eq_right hhm]
      exact (hnext.1.trans hnext.2).symm

end

end MetaMathlibExt
