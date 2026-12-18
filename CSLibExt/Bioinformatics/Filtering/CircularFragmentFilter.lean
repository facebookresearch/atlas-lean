/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.StringMatching.Basic
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Rotate
public import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.BigOperators.Field

/-!
# Fragment filtering for approximate circular string matching

A pattern `x` of length `m ≥ 1` is searched in a text up to rotation. Its rotations
`x^s = x[s..m-1] x[0..s-1]`, `0 ≤ s < m` (`List.rotate`), are exactly the factors of length `m` of
the doubled pattern `x' = x[0..m-1] x[0..m-2]` (`doubledPattern`), of length `2m - 1`. Barton,
Iliopoulos and Pissis find the occurrences of the rotations with at most `k` mismatches
(`HammingLE`: Hamming distance at most `k`) by cutting `x'` into fragments and searching these
exactly: every factor of length `m` of `x'` contains `k + 1` whole fragments, so by the pigeonhole
principle every such occurrence contains a fragment that occurs exactly, at the matching
position. Four fragments of lengths `⌊(2m-1)/4⌋` and `⌈(2m-1)/4⌉` suffice for `k = 0`, in any
order; for general `k` the `2k + 4` fragments between the evenly spread cut points
`c_i = ⌊i(2m-1)/(2k+4)⌋` (`cutPoint`, `fragment`) do, while other orders of their two lengths can
fail.

## Main results

* `fragment_filtering`: Fact 1, Lemma 1, Lemma 2, Lemma 3 for the evenly spread fragments, an
  order of the fragment lengths for which Lemma 3 fails (`m = 8`, `k = 3`), the filter, and the
  expected number of fragment hits (`fragmentHits`) in a uniformly random text.
* `take_drop_doubledPattern`: the factor of `x'` of length `m` at offset `s < m` is `x^s`.
* `exists_matchAt_of_hammingLE`: Lemma 2, also for blocks that may be empty.
* `exists_consecutive_cutPoint`: a factor of length `m` of `x'` contains `k + 1` consecutive
  fragments.
* `exists_fragment_matchAt`: the filter.
* `forall_fragment_ne_nil_iff`: all `2k + 4` fragments are non-empty exactly when
  `2k + 4 ≤ 2m - 1`, that is, `k + 3 ≤ m`.

## Implementation notes

Strings are lists. A factor of length `m` of `x'` is named by its offset `s`, with
`s + m ≤ 2m - 1`, as `x'[s..s+m-1]`, and it contains the fragment between the cut points `a ≤ b`
when `s ≤ a` and `b ≤ s + m`. An occurrence in a text is a `MatchAt` of
`Cslib.Algorithms.Lean.StringMatching.Basic`. `HammingLE k u v` bounds Mathlib's `hammingDist` of
`u` and `v` read as words indexed by their positions. The expected value over a uniformly random
text of length `n` is the average over all `σ^n` words `Fin n → α`.

The fragments can be empty: some of Lemma 1 are when `m ≤ 2`, and some of Lemma 3 are when
`k + 3 > m`. The results hold then too, but an empty fragment occurs at every position of a text.

The source bounds the average running time of its algorithms, which search the fragments with an
Aho–Corasick automaton and verify each hit, by `O((1 + k m / σ^((2m-1)/(2k+4))) n)`, counting the
expected number of fragment hits as `(2k + 4) n / σ^((2m-1)/(2k+4))` (proof of Theorem 2). The
exact expectation is `∑_i (n + 1 - ℓ_i) / σ^(ℓ_i)` over the fragment lengths `ℓ_i`, and it is
bounded here with the exponent `⌊(2m-1)/(2k+4)⌋`, the length of the shortest fragment. The
running-time and space bounds themselves (Theorems 1–3 and Corollaries 1–2 of the source) need
an implementation of the Aho–Corasick automaton and of the verification with a cost and a space
model, and are not stated here.

## References

* C. Barton, C. S. Iliopoulos, S. P. Pissis, *Fast algorithms for approximate circular string
  matching*, Algorithms for Molecular Biology 9 (2014) 9, doi:10.1186/1748-7188-9-9.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Filtering.CircularFragmentFilter

open Finset Cslib.Algorithms.Lean.StringMatching

variable {α : Type*}

/-! ### Definitions -/

/-- **The doubled pattern.** For a pattern $x = x[0..m-1]$ (a list over $\alpha$), the doubled
pattern is $x' = x[0..m-1]\,x[0..m-2]$: the pattern followed by itself without its last symbol.
It has length $2m - 1$ when $m \ge 1$, and is empty when $x$ is.

Source: C. Barton, C. S. Iliopoulos, S. P. Pissis, "Fast algorithms for approximate circular
string matching", Algorithms for Molecular Biology 9 (2014) 9, Fact 1. -/
def doubledPattern (x : List α) : List α :=
  x ++ x.dropLast

/-- **Evenly spread cut points.** For natural numbers $m$, $k$ and $i$, the $i$-th cut point of
the partition of a string of length $2m - 1$ into $2k + 4$ consecutive fragments is
$c_i = \lfloor i(2m-1)/(2k+4) \rfloor$, where $2m - 1$ is read as $0$ when $m = 0$. For
$i < 2k + 4$ the fragment between $c_i$ and $c_{i+1}$ has length $\lfloor (2m-1)/(2k+4) \rfloor$ or
$\lceil (2m-1)/(2k+4) \rceil$, the two lengths of the partition in the source's Lemma 3, which
does not fix their order.

Source: C. Barton, C. S. Iliopoulos, S. P. Pissis, "Fast algorithms for approximate circular
string matching", Algorithms for Molecular Biology 9 (2014) 9, Lemma 3. -/
def cutPoint (m k i : ℕ) : ℕ :=
  i * (2 * m - 1) / (2 * k + 4)

/-- **The fragments of the doubled pattern.** For a pattern $x$ of length $m$ and natural numbers
$k$ and $i < 2k + 4$, the $i$-th fragment is the factor $x'[c_i..c_{i+1}-1]$ of the doubled
pattern $x'$ between the evenly spread cut points $c_i = \lfloor i(2m-1)/(2k+4) \rfloor$ and
$c_{i+1}$. The fragments with $i \ge 2k + 4$ are empty. The source's Lemma 3 fixes only the two
lengths of the fragments, not their order; its Examples 2 and 3 put the longer fragments first.

Source: C. Barton, C. S. Iliopoulos, S. P. Pissis, "Fast algorithms for approximate circular
string matching", Algorithms for Molecular Biology 9 (2014) 9, Lemma 3. -/
def fragment (x : List α) (k i : ℕ) : List α :=
  ((doubledPattern x).drop (cutPoint x.length k i)).take
    (cutPoint x.length k (i + 1) - cutPoint x.length k i)

/-- **Strings within Hamming distance $k$.** For a natural number $k$ and strings $u$ and $v$ over
$\alpha$, $u \equiv_k v$ when $u$ and $v$ have the same length and their Hamming distance, the
number of positions at which they differ, is at most $k$.

Source: C. Barton, C. S. Iliopoulos, S. P. Pissis, "Fast algorithms for approximate circular
string matching", Algorithms for Molecular Biology 9 (2014) 9, Background. -/
def HammingLE [DecidableEq α] (k : ℕ) (u v : List α) : Prop :=
  ∃ h : u.length = v.length, hammingDist u.get (v.get ∘ Fin.cast h) ≤ k

instance [DecidableEq α] (k : ℕ) (u v : List α) : Decidable (HammingLE k u v) :=
  inferInstanceAs (Decidable (∃ _ : _, _))

/-- **Fragment hits.** For a pattern $x$, a natural number $k$ and a text $t$, the number of pairs
$(i, q)$ with $0 \le i < 2k + 4$ and $0 \le q \le |t|$ such that the $i$-th fragment
$x'[c_i..c_{i+1}-1]$ of $x$ occurs in $t$ at position $q$, that is, is a prefix of
$t[q..|t|-1]$.

Source: C. Barton, C. S. Iliopoulos, S. P. Pissis, "Fast algorithms for approximate circular
string matching", Algorithms for Molecular Biology 9 (2014) 9, proof of Theorem 2. -/
def fragmentHits [DecidableEq α] (x : List α) (k : ℕ) (t : List α) : ℕ :=
  ∑ i ∈ range (2 * k + 4), #{q ∈ range (t.length + 1) | fragment x k i <+: t.drop q}

/-! ### Rotations as factors of the doubled pattern (Fact 1) -/

-- The doubled pattern has length `2m - 1`.
theorem length_doubledPattern (x : List α) :
    (doubledPattern x).length = 2 * x.length - 1 := by
  simp only [doubledPattern, List.length_append, List.length_dropLast]
  omega

-- Position `i` of the doubled pattern carries the symbol at position `i mod m` of the pattern.
theorem getElem_doubledPattern (x : List α) {i : ℕ} (hi : i < (doubledPattern x).length) :
    (doubledPattern x)[i] = x[i % x.length]'(Nat.mod_lt _ (by
      rw [length_doubledPattern] at hi; omega)) := by
  have hi' : i < 2 * x.length - 1 := by rwa [length_doubledPattern] at hi
  by_cases h : i < x.length
  · simp only [doubledPattern]
    rw [List.getElem_append_left h]
    simp [Nat.mod_eq_of_lt h]
  · simp only [doubledPattern]
    rw [List.getElem_append_right (by omega), List.getElem_dropLast]
    congr 1
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

-- The factor of length `m` at offset `s < m` of the doubled pattern is the rotation `x^s`.
theorem take_drop_doubledPattern {x : List α} {s : ℕ} (hs : s < x.length) :
    ((doubledPattern x).drop s).take x.length = x.rotate s := by
  have hlen := length_doubledPattern x
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_rotate]
    omega
  · intro j h₁ h₂
    simp only [List.length_take, List.length_drop] at h₁
    rw [List.getElem_take, List.getElem_drop, getElem_doubledPattern, List.getElem_rotate]
    congr 1
    rw [Nat.add_comm]

-- A factor of `l` between positions `a ≤ b` that lie in the window `[s, s + w)` is the factor of
-- that window between `a - s` and `b - s`.
private theorem take_drop_eq_take_drop_window (l : List α) {s w a b : ℕ} (hsa : s ≤ a)
    (hbw : b ≤ s + w) :
    (l.drop a).take (b - a) = (((l.drop s).take w).drop (a - s)).take (b - a) := by
  rw [List.drop_take, List.drop_drop, List.take_take, Nat.add_sub_cancel' hsa]
  congr 1
  omega

-- **Fact 1**, first half: every rotation `x^i` (`0 ≤ i < m`) is a factor of `x'`.
theorem rotate_isInfix_doubledPattern {x : List α} {i : ℕ} (hi : i < x.length) :
    x.rotate i <:+: doubledPattern x := by
  rw [← take_drop_doubledPattern hi]
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

-- **Fact 1**, second half: every factor of `x'` of length `m` is a rotation `x^i` (`0 ≤ i < m`).
theorem exists_eq_rotate_of_isInfix {x u : List α} (hx : x ≠ []) (hu : u <:+: doubledPattern x)
    (hlen : u.length = x.length) : ∃ i < x.length, u = x.rotate i := by
  obtain ⟨s, r, h⟩ := hu
  have hm : 0 < x.length := List.length_pos_iff.2 hx
  have hx' := length_doubledPattern x
  have hlen' : s.length + u.length + r.length = (doubledPattern x).length := by
    rw [← h]; simp [Nat.add_assoc]
  refine ⟨s.length, by omega, ?_⟩
  rw [← take_drop_doubledPattern (by omega), ← h, List.append_assoc, List.drop_left, ← hlen,
    List.take_left]

/-! ### The pigeonhole principle (Lemma 2) -/

-- Pigeonhole over consecutive intervals: if at most `k` positions are marked, one of the `k + 1`
-- consecutive intervals `[b j, b (j + 1))`, `j ≤ k`, of a monotone sequence `b` holds none of them.
private theorem exists_forall_notMem_Ico {b : ℕ → ℕ} (hb : Monotone b) {k : ℕ} {D : Finset ℕ}
    (hD : #D ≤ k) : ∃ j < k + 1, ∀ d ∈ D, d ∉ Set.Ico (b j) (b (j + 1)) := by
  simp only [Set.mem_Ico]
  by_contra! h
  choose! f hfD hf using h
  have hinj : Set.InjOn f (range (k + 1) : Set ℕ) := by
    intro i hi j hj hij
    simp only [coe_range, Set.mem_Iio] at hi hj
    have h1 := hf i hi
    have h2 := hf j hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := hb (show i + 1 ≤ j by omega)
      omega
    · have := hb (show j + 1 ≤ i by omega)
      omega
  have := card_le_card_of_injOn f (fun j hj => hfD j (by simpa using hj)) hinj
  simp only [card_range] at this
  omega

-- The Hamming distance of two strings of the same length counts the positions `j < |u|` at which
-- their entries differ.
private theorem hammingDist_get_eq_card [DecidableEq α] {u v : List α} (h : u.length = v.length) :
    hammingDist u.get (v.get ∘ Fin.cast h) = #{j ∈ range u.length | u[j]? ≠ v[j]?} := by
  rw [hammingDist]
  apply card_nbij (fun i : Fin u.length => (i : ℕ))
  · intro i hi
    rw [mem_coe, mem_filter] at hi
    rw [mem_coe, mem_filter, mem_range, List.getElem?_eq_getElem i.2,
      List.getElem?_eq_getElem (h ▸ i.2)]
    refine ⟨i.2, ?_⟩
    simpa using hi.2
  · intro i _ j _ hij
    exact Fin.ext hij
  · intro j hj
    rw [mem_coe, mem_filter, mem_range] at hj
    obtain ⟨hj₁, hj₂⟩ := hj
    refine ⟨⟨j, hj₁⟩, ?_, rfl⟩
    rw [mem_coe, mem_filter]
    refine ⟨mem_univ _, fun heq => hj₂ ?_⟩
    rw [List.getElem?_eq_getElem hj₁, List.getElem?_eq_getElem (h ▸ hj₁)]
    simpa using heq

-- Positions outside the set of mismatch positions carry equal entries.
private theorem getElem?_eq_of_notMem [DecidableEq α] {u v : List α} (huv : u.length = v.length)
    {j : ℕ} (hj : j ∉ ({j ∈ range u.length | u[j]? ≠ v[j]?} : Finset ℕ)) : u[j]? = v[j]? := by
  by_contra hne
  apply hj
  simp only [mem_filter, mem_range]
  refine ⟨?_, hne⟩
  by_contra hge
  apply hne
  rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

-- Two strings that agree at the positions `a, …, a + ℓ - 1` have the same factor there.
private theorem take_drop_eq_of_getElem?_eq {u v : List α} {a ℓ : ℕ}
    (h : ∀ i < ℓ, u[a + i]? = v[a + i]?) : (u.drop a).take ℓ = (v.drop a).take ℓ := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_take, List.getElem?_drop]
  split_ifs with hi
  · exact h i hi
  · rfl

/-- For lists `u ≡_k v` over a type with decidable equality and a monotone `b : ℕ → ℕ`, there is
some `j ≤ k` for which dropping `b j` entries and then taking `b (j + 1) - b j` entries gives
equal lists. -/
private theorem exists_take_drop_eq_of_hammingLE [DecidableEq α] {k : ℕ} {u v : List α}
    (h : HammingLE k u v) {b : ℕ → ℕ} (hb : Monotone b) :
    ∃ j < k + 1, (u.drop (b j)).take (b (j + 1) - b j) = (v.drop (b j)).take (b (j + 1) - b j) := by
  obtain ⟨huv, hd⟩ := h
  rw [hammingDist_get_eq_card] at hd
  obtain ⟨j, hj, hfree⟩ := exists_forall_notMem_Ico hb hd
  refine ⟨j, hj, take_drop_eq_of_getElem?_eq fun i hi => getElem?_eq_of_notMem huv fun hmem => ?_⟩
  exact hfree _ hmem (Set.mem_Ico.2 ⟨by omega, by omega⟩)

-- **Lemma 2** (pigeonhole): if `y = y₀ y₁ ⋯ y_k` and `z ≡_k y`, some block `y_i` occurs in `z` at
-- the position `|y₀ ⋯ y_{i-1}|` where it starts in `y`. (The blocks may be empty.)
theorem exists_matchAt_of_hammingLE [DecidableEq α] {k : ℕ} {z : List α} {ys : List (List α)}
    (hlen : ys.length = k + 1) (h : HammingLE k z ys.flatten) :
    ∃ i, ∃ hi : i < ys.length, MatchAt ys[i] z (ys.take i).flatten.length := by
  have hb : Monotone fun i => (ys.take i).flatten.length := by
    intro i j hij
    dsimp only
    rw [← Nat.add_sub_cancel' hij, List.take_add, List.flatten_append, List.length_append]
    exact Nat.le_add_right _ _
  obtain ⟨j, hj, heq⟩ := exists_take_drop_eq_of_hammingLE h hb
  have hj' : j < ys.length := by omega
  have hsucc : (ys.take (j + 1)).flatten.length = (ys.take j).flatten.length + ys[j].length := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj', Option.toList_some, List.flatten_append,
      List.length_append, List.flatten_singleton]
  have hsplit : ys.flatten = (ys.take j).flatten ++ (ys[j] ++ (ys.drop (j + 1)).flatten) := by
    rw [← List.flatten_cons, ← List.drop_eq_getElem_cons hj', ← List.flatten_append,
      List.take_append_drop]
  refine ⟨j, hj', ?_, ?_⟩
  · rw [h.1, hsplit, List.length_append]
    exact Nat.le_add_right _ _
  · rw [hsucc, Nat.add_sub_cancel_left, hsplit, List.drop_left, List.take_left] at heq
    rw [List.prefix_iff_eq_take, heq]

/-! ### Evenly spread cut points (Lemma 3) -/

theorem cutPoint_zero (m k : ℕ) : cutPoint m k 0 = 0 := by
  simp [cutPoint]

theorem cutPoint_two_mul_add_four (m k : ℕ) : cutPoint m k (2 * k + 4) = 2 * m - 1 :=
  Nat.mul_div_cancel_left _ (by omega)

theorem monotone_cutPoint (m k : ℕ) : Monotone (cutPoint m k) := fun _ _ hij =>
  Nat.div_le_div_right (Nat.mul_le_mul_right _ hij)

-- Any `k + 2` consecutive fragments span at most `m` positions: `c_{j+k+2} ≤ c_j + m`.
theorem cutPoint_add_le (m k j : ℕ) : cutPoint m k (j + (k + 2)) ≤ cutPoint m k j + m := by
  unfold cutPoint
  have hD : 0 < 2 * k + 4 := by omega
  have hspan : (k + 2) * (2 * m - 1) ≤ m * (2 * k + 4) := by
    rcases m with _ | m
    · simp
    · rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
      nlinarith
  calc (j + (k + 2)) * (2 * m - 1) / (2 * k + 4)
      ≤ (j * (2 * m - 1) + m * (2 * k + 4)) / (2 * k + 4) := by
        apply Nat.div_le_div_right
        rw [Nat.add_mul]
        omega
    _ = j * (2 * m - 1) / (2 * k + 4) + m := Nat.add_mul_div_right _ _ hD

-- The first `k + 1` fragments lie in `[0, m)`: `c_{k+1} < m`.
theorem cutPoint_lt (m k : ℕ) (hm : 0 < m) : cutPoint m k (k + 1) < m := by
  unfold cutPoint
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hm
  rw [show 2 * (0 + m + 1) - 1 = 2 * m + 1 by omega]
  nlinarith

-- The first `k + 3` fragments reach position `m - 1`: `m - 1 ≤ c_{k+3}`.
theorem le_cutPoint (m k : ℕ) : m - 1 ≤ cutPoint m k (k + 3) := by
  unfold cutPoint
  rw [Nat.le_div_iff_mul_le (by omega)]
  rcases m with _ | m
  · simp
  · rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, Nat.add_sub_cancel]
    nlinarith

-- Each fragment has length `⌊(2m-1)/(2k+4)⌋` or `⌈(2m-1)/(2k+4)⌉`.
theorem cutPoint_succ_sub (m k i : ℕ) :
    cutPoint m k (i + 1) - cutPoint m k i = (2 * m - 1) / (2 * k + 4) ∨
      cutPoint m k (i + 1) - cutPoint m k i = (2 * m - 1) ⌈/⌉ (2 * k + 4) := by
  unfold cutPoint
  have hD : 0 < 2 * k + 4 := by omega
  rw [Nat.add_mul, one_mul, Nat.add_div hD, Nat.ceilDiv_eq_add_pred_div,
    Nat.add_sub_assoc (show 1 ≤ 2 * k + 4 by omega), Nat.add_div hD,
    Nat.div_eq_of_lt (show 2 * k + 4 - 1 < 2 * k + 4 by omega),
    Nat.mod_eq_of_lt (show 2 * k + 4 - 1 < 2 * k + 4 by omega)]
  have h₁ := Nat.mod_lt (i * (2 * m - 1)) hD
  have h₂ := Nat.mod_lt (2 * m - 1) hD
  generalize i * (2 * m - 1) / (2 * k + 4) = A at *
  generalize (2 * m - 1) / (2 * k + 4) = d at *
  generalize i * (2 * m - 1) % (2 * k + 4) = b at *
  generalize (2 * m - 1) % (2 * k + 4) = c at *
  split_ifs <;> omega

-- **Lemma 3**: the window `[s, s + m)` of `x'` holds the `k + 1` consecutive fragments
-- `a, …, a + k` for some `a ≤ k + 3`.
theorem exists_consecutive_cutPoint {m k s : ℕ} (hm : 0 < m) (hs : s + m ≤ 2 * m - 1) :
    ∃ a ≤ k + 3, ∀ i, a ≤ i → i ≤ a + k →
      s ≤ cutPoint m k i ∧ cutPoint m k (i + 1) ≤ s + m := by
  have hex : ∃ a, s ≤ cutPoint m k a := ⟨k + 3, le_trans (by omega) (le_cutPoint m k)⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (le_trans (by omega) (le_cutPoint m k)),
    fun i hai hia => ⟨le_trans (Nat.find_spec hex) (monotone_cutPoint m k hai), ?_⟩⟩
  calc cutPoint m k (i + 1) ≤ cutPoint m k (Nat.find hex + k + 1) :=
        monotone_cutPoint m k (by omega)
    _ ≤ s + m := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
      · rw [h0, zero_add]
        have := cutPoint_lt m k hm
        omega
      · have hlt : cutPoint m k (Nat.find hex - 1) < s := by
          have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
          omega
        have := cutPoint_add_le m k (Nat.find hex - 1)
        rw [show Nat.find hex - 1 + (k + 2) = Nat.find hex + k + 1 by omega] at this
        omega

-- **Lemma 3**, counted: the window `[s, s + m)` of `x'` holds at least `k + 1` fragments.
theorem le_card_filter_cutPoint {m k s : ℕ} (hm : 0 < m) (hs : s + m ≤ 2 * m - 1) :
    k + 1 ≤ #{i ∈ range (2 * k + 4) | s ≤ cutPoint m k i ∧ cutPoint m k (i + 1) ≤ s + m} := by
  obtain ⟨a, ha, h⟩ := exists_consecutive_cutPoint (k := k) hm hs
  calc k + 1 = #(Ico a (a + k + 1)) := by rw [Nat.card_Ico]; omega
    _ ≤ _ := card_le_card fun i hi => by
      simp only [mem_Ico] at hi
      simp only [mem_filter, mem_range]
      exact ⟨by omega, h i hi.1 (by omega)⟩

-- Cut points `c 0 = 0 ≤ c 1 ≤ ⋯ ≤ c N` cut `l.take (c N)` into consecutive factors.
private theorem flatten_map_range_take_drop (l : List α) {c : ℕ → ℕ} (hc : Monotone c)
    (h0 : c 0 = 0) (N : ℕ) :
    ((List.range N).map fun i => (l.drop (c i)).take (c (i + 1) - c i)).flatten =
      l.take (c N) := by
  induction N with
  | zero => simp [h0]
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, ih]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [← List.take_add, Nat.add_sub_cancel' (hc (Nat.le_succ N))]

-- The `2k + 4` fragments partition the doubled pattern.
theorem flatten_map_fragment (x : List α) (k : ℕ) :
    ((List.range (2 * k + 4)).map (fragment x k)).flatten = doubledPattern x := by
  have := flatten_map_range_take_drop (doubledPattern x) (monotone_cutPoint x.length k)
    (cutPoint_zero x.length k) (2 * k + 4)
  rw [cutPoint_two_mul_add_four, ← length_doubledPattern, List.take_length] at this
  exact this

-- The `i`-th fragment, `i < 2k + 4`, has length `c_{i+1} - c_i`.
theorem length_fragment (x : List α) {k i : ℕ} (hi : i < 2 * k + 4) :
    (fragment x k i).length = cutPoint x.length k (i + 1) - cutPoint x.length k i := by
  have h := monotone_cutPoint x.length k (show i + 1 ≤ 2 * k + 4 by omega)
  rw [cutPoint_two_mul_add_four, ← length_doubledPattern] at h
  simp only [fragment, List.length_take, List.length_drop]
  omega

/-! ### Lemma 1 -/

-- **Lemma 1**: for any partition of `x'` (length `2m - 1`) into `4` consecutive fragments of
-- lengths `⌊(2m-1)/4⌋` and `⌈(2m-1)/4⌉`, every window `[s, s + m)` holds one of them.
theorem exists_cut_in_window_of_four {m : ℕ} (hm : 0 < m) {c : ℕ → ℕ} (h0 : c 0 = 0)
    (h4 : c 4 = 2 * m - 1)
    (hc : ∀ i < 4, c (i + 1) = c i + (2 * m - 1) / 4 ∨ c (i + 1) = c i + (2 * m - 1) ⌈/⌉ 4)
    {s : ℕ} (hs : s + m ≤ 2 * m - 1) : ∃ i < 4, s ≤ c i ∧ c (i + 1) ≤ s + m := by
  have h₁ : c 1 = c 0 + (2 * m - 1) / 4 ∨ c 1 = c 0 + (2 * m - 1) ⌈/⌉ 4 := hc 0 (by norm_num)
  have h₂ : c 2 = c 1 + (2 * m - 1) / 4 ∨ c 2 = c 1 + (2 * m - 1) ⌈/⌉ 4 := hc 1 (by norm_num)
  have h₃ : c 3 = c 2 + (2 * m - 1) / 4 ∨ c 3 = c 2 + (2 * m - 1) ⌈/⌉ 4 := hc 2 (by norm_num)
  have h₄ : c 4 = c 3 + (2 * m - 1) / 4 ∨ c 4 = c 3 + (2 * m - 1) ⌈/⌉ 4 := hc 3 (by norm_num)
  simp only [Nat.ceilDiv_eq_add_pred_div] at h₁ h₂ h₃ h₄
  by_cases hs₀ : s ≤ c 0
  · exact ⟨0, by norm_num, hs₀, show c 1 ≤ s + m by omega⟩
  by_cases hs₁ : s ≤ c 1
  · exact ⟨1, by norm_num, hs₁, show c 2 ≤ s + m by omega⟩
  by_cases hs₂ : s ≤ c 2
  · exact ⟨2, by norm_num, hs₂, show c 3 ≤ s + m by omega⟩
  exact ⟨3, by norm_num, by omega, show c 4 ≤ s + m by omega⟩

-- A factor `x'[a..b-1]` of `x'` inside the window `[s, s + m)`, `s < m`, is a factor of `x^s`.
theorem take_drop_isInfix_rotate {x : List α} {s a b : ℕ} (hs : s < x.length) (hsa : s ≤ a)
    (hb : b ≤ s + x.length) : ((doubledPattern x).drop a).take (b - a) <:+: x.rotate s := by
  rw [take_drop_eq_take_drop_window _ hsa hb, take_drop_doubledPattern hs]
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

/-! ### The filter -/

-- **The filter** (Lemmas 2 and 3): if `t[p..p+m-1] ≡_k x^s`, one of the `k + 1` fragments inside
-- the window `[s, s + m)` of `x'` occurs exactly in `t` at the matching position.
theorem exists_fragment_matchAt [DecidableEq α] {x : List α} (hx : x ≠ []) (k : ℕ)
    {t : List α} {p s : ℕ} (hp : p + x.length ≤ t.length) (hs : s < x.length)
    (h : HammingLE k ((t.drop p).take x.length) (x.rotate s)) :
    ∃ i < 2 * k + 4, s ≤ cutPoint x.length k i ∧ cutPoint x.length k (i + 1) ≤ s + x.length ∧
      MatchAt (fragment x k i) t (p + (cutPoint x.length k i - s)) := by
  have hm : 0 < x.length := List.length_pos_iff.2 hx
  obtain ⟨a, ha, hwin⟩ := exists_consecutive_cutPoint (k := k) hm
    (show s + x.length ≤ 2 * x.length - 1 by omega)
  have hb : Monotone fun j => cutPoint x.length k (a + j) - s := fun _ _ hij =>
    Nat.sub_le_sub_right (monotone_cutPoint x.length k (by omega)) s
  obtain ⟨j, hj, heq⟩ := exists_take_drop_eq_of_hammingLE h hb
  obtain ⟨hsi, hi1⟩ := hwin (a + j) (by omega) (by omega)
  refine ⟨a + j, by omega, hsi, hi1, ?_, ?_⟩
  · have := monotone_cutPoint x.length k (show a + j ≤ a + j + 1 by omega)
    omega
  · rw [List.prefix_iff_eq_take, length_fragment x (by omega)]
    have hfrag := take_drop_eq_take_drop_window (doubledPattern x) hsi hi1
    rw [take_drop_doubledPattern hs] at hfrag
    have htext := take_drop_eq_take_drop_window (t.drop p) (Nat.zero_le (cutPoint x.length k
      (a + j) - s)) (show cutPoint x.length k (a + j + 1) - s ≤ 0 + x.length by omega)
    rw [List.drop_zero, List.drop_drop, Nat.sub_sub_sub_cancel_right hsi, Nat.sub_zero] at htext
    rw [Nat.sub_sub_sub_cancel_right hsi] at heq
    rw [fragment, hfrag, htext]
    exact heq.symm

-- Every fragment is at least `⌊(2m-1)/(2k+4)⌋` long.
theorem div_le_length_fragment (x : List α) {k i : ℕ} (hi : i < 2 * k + 4) :
    (2 * x.length - 1) / (2 * k + 4) ≤ (fragment x k i).length := by
  rw [length_fragment x hi]
  rcases cutPoint_succ_sub x.length k i with h | h <;> rw [h]
  rw [Nat.ceilDiv_eq_add_pred_div]
  exact Nat.div_le_div_right (Nat.le_add_right _ _)

-- All `2k + 4` fragments are non-empty exactly when `2k + 4 ≤ 2m - 1`, that is, `k + 3 ≤ m`.
theorem forall_fragment_ne_nil_iff (x : List α) (k : ℕ) :
    (∀ i < 2 * k + 4, fragment x k i ≠ []) ↔ 2 * k + 4 ≤ 2 * x.length - 1 := by
  constructor
  · intro h
    have key : ∀ i ≤ 2 * k + 4, i ≤ cutPoint x.length k i := by
      intro i hi
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        have hpos : 0 < (fragment x k i).length := List.length_pos_iff.2 (h i (by omega))
        rw [length_fragment x (by omega)] at hpos
        have := ih (by omega)
        omega
    have := key (2 * k + 4) le_rfl
    rwa [cutPoint_two_mul_add_four] at this
  · intro h i hi
    have h₁ := div_le_length_fragment x hi
    have h₂ : 1 ≤ (2 * x.length - 1) / (2 * k + 4) := (Nat.one_le_div_iff (by omega)).2 h
    exact List.ne_nil_of_length_pos (by omega)

/-! ### Fragment hits in a uniformly random text -/

section Random

variable [Fintype α] [DecidableEq α]

-- Exactly `σ^(n - |w|)` of the `σ^n` texts of length `n` start with the word `w`, when `|w| ≤ n`.
private theorem card_isPrefix_ofFn (w : List α) (n : ℕ) :
    #{t : Fin n → α | w <+: List.ofFn t} =
      if w.length ≤ n then Fintype.card α ^ (n - w.length) else 0 := by
  induction w generalizing n with
  | nil => simp
  | cons a w ih =>
    cases n with
    | zero => simp
    | succ n =>
      have hcard : #{t : Fin (n + 1) → α | a :: w <+: List.ofFn t} =
          #{f : Fin n → α | w <+: List.ofFn f} := by
        apply card_nbij' (fun t => Fin.tail t) (fun f => Fin.cons a f)
        · intro t ht
          rw [mem_coe, mem_filter, List.ofFn_succ, List.cons_prefix_cons] at ht
          rw [mem_coe, mem_filter]
          exact ⟨mem_univ _, ht.2.2⟩
        · intro f hf
          rw [mem_coe, mem_filter] at hf
          rw [mem_coe, mem_filter, List.ofFn_cons, List.cons_prefix_cons]
          exact ⟨mem_univ _, rfl, hf.2⟩
        · intro t ht
          rw [mem_coe, mem_filter, List.ofFn_succ, List.cons_prefix_cons] at ht
          dsimp only
          rw [ht.2.1]
          exact Fin.cons_self_tail t
        · intro f _
          exact Fin.tail_cons _ _
      rw [hcard, ih, List.length_cons]
      split_ifs <;> first | rfl | omega | (congr 1; omega)

-- Exactly `σ^(n - |w|)` of the `σ^n` texts of length `n` have the word `w` at position `q ≤ n`,
-- when `q + |w| ≤ n`, and none do otherwise.
private theorem card_isPrefix_drop_ofFn (w : List α) {q n : ℕ} (hq : q ≤ n) :
    #{t : Fin n → α | w <+: (List.ofFn t).drop q} =
      if q + w.length ≤ n then Fintype.card α ^ (n - w.length) else 0 := by
  induction q generalizing n with
  | zero => simpa using card_isPrefix_ofFn w n
  | succ q ih =>
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hcard : #{t : Fin (n + 1) → α | w <+: (List.ofFn t).drop (q + 1)} =
        Fintype.card α * #{f : Fin n → α | w <+: (List.ofFn f).drop q} := by
      rw [← card_univ, ← card_product]
      apply card_nbij' (fun t => (t 0, Fin.tail t)) (fun p => Fin.cons p.1 p.2)
      · intro t ht
        rw [mem_coe, mem_filter, List.ofFn_succ, List.drop_succ_cons] at ht
        rw [mem_coe, mem_product, mem_filter]
        exact ⟨mem_univ _, mem_univ _, ht.2⟩
      · intro p hp
        rw [mem_coe, mem_product, mem_filter] at hp
        rw [mem_coe, mem_filter, List.ofFn_cons, List.drop_succ_cons]
        exact ⟨mem_univ _, hp.2.2⟩
      · intro t _
        exact Fin.cons_self_tail t
      · intro p _
        simp
    rw [hcard, ih (by omega)]
    split_ifs with h₁ h₂ h₂
    · rw [← pow_succ']
      congr 1
      omega
    · omega
    · omega
    · rfl

-- Summed over all `σ^n` texts of length `n`, the fragment hits number
-- `∑_{i < 2k+4} (n + 1 - ℓ_i) σ^(n - ℓ_i)`, where `ℓ_i` is the length of the `i`-th fragment.
theorem sum_fragmentHits (x : List α) (k n : ℕ) :
    ∑ t : Fin n → α, fragmentHits x k (List.ofFn t) =
      ∑ i ∈ range (2 * k + 4),
        (n + 1 - (fragment x k i).length) * Fintype.card α ^ (n - (fragment x k i).length) := by
  simp only [fragmentHits, List.length_ofFn]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [card_filter]
  rw [sum_comm]
  have hq : ∀ q ∈ range (n + 1), (∑ t : Fin n → α,
      if fragment x k i <+: (List.ofFn t).drop q then 1 else 0) =
      if q + (fragment x k i).length ≤ n then
        Fintype.card α ^ (n - (fragment x k i).length) else 0 := by
    intro q hq
    rw [← card_filter, card_isPrefix_drop_ofFn _ (by simpa [Nat.lt_succ_iff] using hq)]
  rw [sum_congr rfl hq, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
  congr 1
  rw [show {q ∈ range (n + 1) | q + (fragment x k i).length ≤ n} =
    range (n + 1 - (fragment x k i).length) by ext q; simp only [mem_filter, mem_range]; omega]
  exact card_range _

-- **The expected number of fragment hits** in a uniformly random text of length `n`.
theorem sum_fragmentHits_div {x : List α} (hx : x ≠ []) (k n : ℕ) :
    (∑ t : Fin n → α, (fragmentHits x k (List.ofFn t) : ℝ)) / (Fintype.card α : ℝ) ^ n =
      ∑ i ∈ range (2 * k + 4), ((n + 1 - (fragment x k i).length : ℕ) : ℝ) /
        (Fintype.card α : ℝ) ^ (fragment x k i).length := by
  have hσ : (0 : ℝ) < Fintype.card α := by
    have : Nonempty α := ⟨x.head hx⟩
    exact_mod_cast Fintype.card_pos
  rw [← Nat.cast_sum, sum_fragmentHits, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.cast_mul, Nat.cast_pow]
  by_cases hℓ : (fragment x k i).length ≤ n
  · rw [eq_div_iff (by positivity), div_mul_eq_mul_div, mul_assoc, ← pow_add,
      Nat.sub_add_cancel hℓ, mul_div_assoc, div_self (by positivity), mul_one]
  · rw [show n + 1 - (fragment x k i).length = 0 by omega]
    simp

-- **The expected number of fragment hits** is at most `(2k + 4)(n + 1) / σ^⌊(2m-1)/(2k+4)⌋`.
theorem sum_fragmentHits_div_le {x : List α} (hx : x ≠ []) (k n : ℕ) :
    (∑ t : Fin n → α, (fragmentHits x k (List.ofFn t) : ℝ)) / (Fintype.card α : ℝ) ^ n ≤
      (2 * k + 4) * (n + 1) / (Fintype.card α : ℝ) ^ ((2 * x.length - 1) / (2 * k + 4)) := by
  have hσ : (1 : ℝ) ≤ Fintype.card α := by
    have : Nonempty α := ⟨x.head hx⟩
    exact_mod_cast Fintype.card_pos
  rw [sum_fragmentHits_div hx]
  calc ∑ i ∈ range (2 * k + 4), ((n + 1 - (fragment x k i).length : ℕ) : ℝ) /
        (Fintype.card α : ℝ) ^ (fragment x k i).length
      ≤ ∑ _i ∈ range (2 * k + 4), ((n + 1 : ℝ)) /
          (Fintype.card α : ℝ) ^ ((2 * x.length - 1) / (2 * k + 4)) := by
        refine sum_le_sum fun i hi => div_le_div₀ (by positivity) ?_ (by positivity)
          (pow_le_pow_right₀ hσ (div_le_length_fragment x (mem_range.1 hi)))
        exact_mod_cast Nat.sub_le _ _
    _ = (2 * k + 4) * (n + 1) / (Fintype.card α : ℝ) ^ ((2 * x.length - 1) / (2 * k + 4)) := by
        rw [sum_const, card_range, nsmul_eq_mul, mul_div_assoc]
        push_cast
        ring

end Random

/-! ### The page statement -/

/-- **Fragment filtering for approximate circular string matching.** Let $x = x[0..m-1]$ be a
pattern of length $m \ge 1$ over a finite alphabet $\alpha$ of size $\sigma$, and let $k$ be a
natural number. Write $x' = x[0..m-1]\,x[0..m-2]$ for the doubled pattern, of length $2m - 1$,
$x^s = x[s..m-1]\,x[0..s-1]$ ($0 \le s < m$) for the rotations of $x$, and $u \equiv_k v$ when
the strings $u$ and $v$ have the same length and differ in at most $k$ positions. Let
$c_i = \lfloor i(2m-1)/(2k+4) \rfloor$ for $0 \le i \le 2k + 4$, and let $\ell_i = c_{i+1} - c_i$
be the length of the fragment $x'[c_i..c_{i+1}-1]$ for $0 \le i < 2k + 4$. Then:

1. (Fact 1) every rotation $x^s$ is a factor of $x'$, and every factor of $x'$ of length $m$ is a
   rotation $x^s$ for some $0 \le s < m$;
2. (Lemma 1) if cut points $0 = d_0, d_1, d_2, d_3, d_4 = 2m - 1$ cut $x'$ into $4$ consecutive
   fragments $x'[d_i..d_{i+1}-1]$, each of length $\lfloor (2m-1)/4 \rfloor$ or
   $\lceil (2m-1)/4 \rceil$ in any order, then every factor $x'[s..s+m-1]$ of length $m$
   contains one of them ($s \le d_i$ and $d_{i+1} \le s + m$ for some $i < 4$), which is then a
   factor of the rotation $x^s$;
3. (Lemma 2) if a string $y = y_0 y_1 \cdots y_k$ is the concatenation of $k + 1$ non-empty
   strings and $z \equiv_k y$, then for some $i \le k$ the block $y_i$, which starts at position
   $j = |y_0 \cdots y_{i-1}|$ of $y$, occurs in $z$ at position $j$;
4. (Lemma 3) the $2k + 4$ fragments $x'[c_i..c_{i+1}-1]$, $0 \le i < 2k + 4$, partition $x'$,
   each has length $\lfloor (2m-1)/(2k+4) \rfloor$ or $\lceil (2m-1)/(2k+4) \rceil$, and every
   factor $x'[s..s+m-1]$ of length $m$ contains at least $k + 1$ of them: $s \le c_i$ and
   $c_{i+1} \le s + m$ for at least $k + 1$ indices $i < 2k + 4$;
5. Lemma 3 can fail when the two lengths are arranged otherwise: for $m = 8$ and $k = 3$, the
   $2k + 4 = 10$ lengths $2, 2, 2, 2, 2, 1, 1, 1, 1, 1$, each $\lfloor 15/10 \rfloor = 1$ or
   $\lceil 15/10 \rceil = 2$ and with sum $2m - 1 = 15$, cut $x'$ into consecutive fragments of
   which the factor $x'[1..8]$ contains only $3 < k + 1$;
6. (the filter) if a text $t$ has a factor $t[p..p+m-1] \equiv_k x^s$ with $0 \le s < m$, then
   for some $i < 2k + 4$ the fragment $x'[c_i..c_{i+1}-1]$ lies in $x'[s..s+m-1]$
   ($s \le c_i$ and $c_{i+1} \le s + m$) and occurs in $t$ at position $p + c_i - s$;
7. for a uniformly random text of length $n$, each of the $\sigma^n$ texts being equally likely,
   the expected number of pairs $(i, q)$ with $0 \le i < 2k + 4$ and $0 \le q \le n$ such that
   the fragment $x'[c_i..c_{i+1}-1]$ occurs in the text at position $q$ is
   $\sum_{i < 2k+4} (n + 1 - \ell_i)/\sigma^{\ell_i}$, where $n + 1 - \ell_i$ is read as $0$ when
   $\ell_i > n$, and it is at most $(2k + 4)(n + 1)/\sigma^{\lfloor (2m-1)/(2k+4) \rfloor}$.

The source states Lemma 3 for any arrangement of the two fragment lengths, which item 5 shows to
fail for containment in the factor; item 4 proves it for the evenly spread cut points. Item 7
gives exactly the expected number of fragment occurrences, which the source counts as
$(2k+4)n/\sigma^{(2m-1)/(2k+4)}$.

All $2k + 4$ fragments are non-empty exactly when $k + 3 \le m$ (`forall_fragment_ne_nil_iff`).
Otherwise some of them are empty. An empty fragment occurs at every position of every text, so it
counts in items 4 and 7, and when one lies in $x'[s..s+m-1]$, item 6 holds through it whatever $t$
is.

Source: C. Barton, C. S. Iliopoulos, S. P. Pissis, "Fast algorithms for approximate circular
string matching", Algorithms for Molecular Biology 9 (2014) 9, Fact 1, Lemmas 1–3 and the proof
of Theorem 2, <https://doi.org/10.1186/1748-7188-9-9>. -/
theorem fragment_filtering [Fintype α] [DecidableEq α] {x : List α} (hx : x ≠ []) (k : ℕ) :
    ((∀ s < x.length, x.rotate s <:+: doubledPattern x) ∧
      ∀ u, u <:+: doubledPattern x → u.length = x.length →
        ∃ s < x.length, u = x.rotate s) ∧
    (∀ d : ℕ → ℕ, d 0 = 0 → d 4 = 2 * x.length - 1 →
      (∀ i < 4, d (i + 1) = d i + (2 * x.length - 1) / 4 ∨
        d (i + 1) = d i + (2 * x.length - 1) ⌈/⌉ 4) →
      ∀ s, s + x.length ≤ 2 * x.length - 1 →
        ∃ i < 4, s ≤ d i ∧ d (i + 1) ≤ s + x.length ∧
          ((doubledPattern x).drop (d i)).take (d (i + 1) - d i) <:+: x.rotate s) ∧
    (∀ (z : List α) (ys : List (List α)), ys.length = k + 1 → (∀ y ∈ ys, y ≠ []) →
      HammingLE k z ys.flatten →
        ∃ i, ∃ hi : i < ys.length, MatchAt ys[i] z (ys.take i).flatten.length) ∧
    (((List.range (2 * k + 4)).map (fragment x k)).flatten = doubledPattern x ∧
      (∀ i < 2 * k + 4, (fragment x k i).length = (2 * x.length - 1) / (2 * k + 4) ∨
        (fragment x k i).length = (2 * x.length - 1) ⌈/⌉ (2 * k + 4)) ∧
      ∀ s, s + x.length ≤ 2 * x.length - 1 →
        k + 1 ≤ #{i ∈ range (2 * k + 4) |
          s ≤ cutPoint x.length k i ∧ cutPoint x.length k (i + 1) ≤ s + x.length}) ∧
    (let ℓs : List ℕ := [2, 2, 2, 2, 2, 1, 1, 1, 1, 1];
      ℓs.length = 2 * 3 + 4 ∧ ℓs.sum = 2 * 8 - 1 ∧
      (∀ ℓ ∈ ℓs, ℓ = (2 * 8 - 1) / (2 * 3 + 4) ∨ ℓ = (2 * 8 - 1) ⌈/⌉ (2 * 3 + 4)) ∧
      #{i ∈ range (2 * 3 + 4) | 1 ≤ (ℓs.take i).sum ∧ (ℓs.take (i + 1)).sum ≤ 1 + 8} = 3) ∧
    (∀ (t : List α) (p s : ℕ), p + x.length ≤ t.length → s < x.length →
      HammingLE k ((t.drop p).take x.length) (x.rotate s) →
        ∃ i < 2 * k + 4, s ≤ cutPoint x.length k i ∧
          cutPoint x.length k (i + 1) ≤ s + x.length ∧
          MatchAt (fragment x k i) t (p + (cutPoint x.length k i - s))) ∧
    ∀ n : ℕ,
      (∑ t : Fin n → α, (fragmentHits x k (List.ofFn t) : ℝ)) / (Fintype.card α : ℝ) ^ n =
          ∑ i ∈ range (2 * k + 4), ((n + 1 - (fragment x k i).length : ℕ) : ℝ) /
            (Fintype.card α : ℝ) ^ (fragment x k i).length ∧
        (∑ t : Fin n → α, (fragmentHits x k (List.ofFn t) : ℝ)) / (Fintype.card α : ℝ) ^ n ≤
          (2 * k + 4) * (n + 1) /
            (Fintype.card α : ℝ) ^ ((2 * x.length - 1) / (2 * k + 4)) := by
  have hm : 0 < x.length := List.length_pos_iff.2 hx
  refine ⟨⟨fun s hs => rotate_isInfix_doubledPattern hs,
      fun u hu hlen => exists_eq_rotate_of_isInfix hx hu hlen⟩, ?_, ?_, ⟨flatten_map_fragment x k,
      fun i hi => ?_, fun s hs => le_card_filter_cutPoint hm hs⟩, ?_,
    fun t p s hp hs h => exists_fragment_matchAt hx k hp hs h,
    fun n => ⟨sum_fragmentHits_div hx k n, sum_fragmentHits_div_le hx k n⟩⟩
  · intro d h0 h4 hd s hs
    obtain ⟨i, hi, hsi, hi1⟩ := exists_cut_in_window_of_four hm h0 h4 hd hs
    exact ⟨i, hi, hsi, hi1, take_drop_isInfix_rotate (by omega) hsi hi1⟩
  · intro z ys hlen _ h
    exact exists_matchAt_of_hammingLE hlen h
  · rw [length_fragment x hi]
    exact cutPoint_succ_sub x.length k i
  · decide

end Cslib.Bioinformatics.Filtering.CircularFragmentFilter
