/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.WythoffTerminalPositions
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Nth

/-!
# Morphic coding of the level-two Wythoff mex pairs

The theorem `wythoffTerminal_two_morphic` constructs the limit of the sixteen-letter
substitution `f₂` and identifies its coded letters at both coordinates of the mex pairs of
`K²`, Wythoff's game in which every position `(x, y)` with `x + y ≤ 2` is terminal.

The iterates `f₂ᵏ(0)` are nested prefixes of strictly growing length, which gives a limit
word. The rest of the proof works with an arbitrary limit word `w`. Each position of `w` past
the origin lies in the image block of an earlier letter, so every three-letter factor of `w`
belongs to an explicit list of twenty-four words, closed under taking three-letter factors of
images. Checking the substitution and this list shows that `b`-coded letters occur only at the
start of image blocks, that the image block of the letter at position `k + 2` starts with a
`b`-coded letter exactly when the letter at position `k` is coded `a`, and that this block
starts at position `k + 3` plus the number of `a`-coded letters before position `k`, minus a
correction that vanishes when the letter at position `k` is coded `a`. Hence the `n`-th
`b`-coded position lies `n + 3` places after the `n`-th `a`-coded position, every position is
one of the two, and the enumerations shifted by `3` satisfy the recursion defining the mex
sequence.

## References

* Antoine Renard and Michel Rigo, *Variants of Wythoff Game With Terminal Positions or Blocking
  Maneuvers*, Journal of Integer Sequences 29 (2026), Article 26.1.6, Proposition 23.
-/

namespace MetaMathlibExt
namespace wythoffTerminal_two_morphic

private def subst : Fin 16 → List (Fin 16) := ![[0, 1], [2], [3, 4], [5, 6], [7], [8, 9], [10],
  [11, 12], [10, 13], [14], [10, 13], [5, 6], [15], [5], [8, 9], [11, 12]]

private def code : Fin 16 → Bool := fun c => decide (c ∉ ({3, 5, 7, 10} : Finset (Fin 16)))

-- Letters whose image starts with a letter coded `b`.
private def isD (c : Fin 16) : Bool := decide (c ∈ ({2, 3, 4, 6, 8, 10, 11, 13} : Finset (Fin 16)))

-- The correction term: a `b`-coded letter followed by a letter with a one-letter image.
private def corr (x y : Fin 16) : ℕ := if code x = false ∧ (subst y).length = 1 then 1 else 0

-- The three-letter factors of the limit word.
private def triples : List (Fin 16 × Fin 16 × Fin 16) :=
  [(0, 1, 2), (1, 2, 3), (2, 3, 4), (3, 4, 5), (4, 5, 6), (5, 6, 7), (5, 6, 15), (5, 8, 9),
    (6, 7, 8), (6, 15, 10), (7, 8, 9), (8, 9, 10), (9, 10, 11), (9, 10, 13), (10, 11, 12),
    (10, 13, 5), (10, 13, 14), (11, 12, 10), (12, 10, 13), (13, 5, 6), (13, 5, 8), (13, 14, 10),
    (14, 10, 13), (15, 10, 13)]

private def window (x y z : Fin 16) : List (Fin 16) := subst x ++ subst y ++ subst z

private theorem triples_closed : ∀ t ∈ triples, ∀ o < (subst t.1).length,
    ((window t.1 t.2.1 t.2.2).getD o 0, (window t.1 t.2.1 t.2.2).getD (o + 1) 0,
      (window t.1 t.2.1 t.2.2).getD (o + 2) 0) ∈ triples := by
  intro t ht
  simp only [triples, List.mem_cons, List.not_mem_nil, or_false] at ht
  repeat' rcases ht with rfl | ht
  all_goals decide

private theorem triples_spec : ∀ t ∈ triples,
    (subst t.2.2).length + corr t.2.1 t.2.2 =
        1 + (if code t.1 then 1 else 0) + corr t.1 t.2.1 ∧
      isD t.2.2 = code t.1 ∧ (code t.1 = false → code t.2.1 = true) := by
  intro t ht
  simp only [triples, List.mem_cons, List.not_mem_nil, or_false] at ht
  repeat' rcases ht with rfl | ht
  all_goals decide

private theorem subst_length : ∀ c : Fin 16, 1 ≤ (subst c).length ∧ (subst c).length ≤ 2 := by
  decide

private theorem code_first : ∀ c : Fin 16, code ((subst c).getD 0 0) = !isD c := by decide

private theorem code_second : ∀ c : Fin 16, code ((subst c).getD 1 0) = true := by decide

private def word (k : ℕ) : List (Fin 16) := morphIterate subst k [0]

private theorem length_le_extend (v : List (Fin 16)) : v.length ≤ (morphExtend subst v).length := by
  induction v with
  | nil => rfl
  | cons c v ih =>
    change (c :: v).length ≤ (subst c ++ morphExtend subst v).length
    have := (subst_length c).1
    simp only [List.length_cons, List.length_append]
    omega

private theorem word_head (k : ℕ) : ∃ t, word k = 0 :: t := by
  induction k with
  | zero => exact ⟨[], rfl⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨1 :: morphExtend subst t, by
      change morphExtend subst (word k) = _
      rw [ht]
      rfl⟩

private theorem word_length (k : ℕ) : k + 1 ≤ (word k).length := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    obtain ⟨t, ht⟩ := word_head k
    have h : (word (k + 1)).length = 2 + (morphExtend subst t).length := by
      change (morphIterate subst (k + 1) [0]).length = _
      rw [morphIterate_succ]
      change (morphExtend subst (word k)).length = _
      rw [ht]
      change (subst 0 ++ morphExtend subst t).length = _
      rw [List.length_append]
      rfl
    have := length_le_extend t
    rw [ht, List.length_cons] at ih
    omega

private theorem word_prefix {k l : ℕ} (h : k ≤ l) : word k <+: word l := by
  induction l, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ l _ ih =>
    apply ih.trans
    change morphIterate subst l [0] <+: morphIterate subst (l + 1) [0]
    rw [morphIterate_succ_right]
    exact morphIterate_prefix (show [0] <+: morphExtend subst [0] from ⟨[1], rfl⟩) subst l

private theorem omegaLimit : ∃ w : ℕ → Fin 16, IsOmegaLimit subst 0 w := by
  refine ⟨fun i => (word i)[i]'(word_length i), fun M => ⟨M, Nat.le_of_succ_le (word_length M)⟩,
    fun k i hi => ?_⟩
  rcases le_total k i with h | h
  · exact (word_prefix h).getElem hi
  · exact ((word_prefix h).getElem (word_length i)).symm

section limit

private theorem word_get {w : ℕ → Fin 16}
    (hw : IsOmegaLimit subst 0 w) (k i : ℕ) (hi : i < (word k).length) :
    (word k)[i] = w i :=
  hw.2 k i hi

private theorem limit_zero {w : ℕ → Fin 16}
    (hw : IsOmegaLimit subst 0 w) : w 0 = 0 ∧ w 1 = 1 ∧ w 2 = 2 :=
  ⟨(word_get hw 2 0 (by decide)).symm, (word_get hw 2 1 (by decide)).symm,
    (word_get hw 2 2 (by decide)).symm⟩

-- The start of the image block of the letter at position `k`.
private def start (w : ℕ → Fin 16) : ℕ → ℕ
  | 0 => 0
  | k + 1 => start w k + (subst (w k)).length

private theorem start_take {w : ℕ → Fin 16}
    (hw : IsOmegaLimit subst 0 w) (n k : ℕ) (h : k ≤ (word n).length) :
    (morphExtend subst ((word n).take k)).length = start w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk : k < (word n).length := h
    rw [List.take_succ_eq_append_getElem hk, morphExtend_append, List.length_append,
      ih hk.le, morphExtend_singleton, word_get hw n k hk]
    rfl

private theorem block_get {w : ℕ → Fin 16} (hw : IsOmegaLimit subst 0 w) (k i : ℕ)
    (hi : i < (subst (w k)).length) : w (start w k + i) = (subst (w k))[i] := by
  have hk : k < (word k).length := word_length k
  have hp : morphExtend subst ((word k).take k) ++ subst (w k) <+: word (k + 1) := by
    refine ⟨morphExtend subst ((word k).drop (k + 1)), ?_⟩
    change _ = morphExtend subst (word k)
    rw [← word_get hw k k hk, List.append_assoc, ← morphExtend_singleton subst,
      ← morphExtend_append, ← morphExtend_append, List.singleton_append,
      List.getElem_cons_drop, List.take_append_drop]
  have hstart := start_take hw k k hk.le
  have hb : start w k + i < (morphExtend subst ((word k).take k) ++ subst (w k)).length := by
    rw [List.length_append, hstart]
    omega
  rw [← word_get hw (k + 1) _ (hb.trans_le hp.length_le), ← hp.getElem hb,
    List.getElem_append_right (by omega)]
  simp only [hstart, Nat.add_sub_cancel_left]

private theorem block_getD {w : ℕ → Fin 16} (hw : IsOmegaLimit subst 0 w) (k i : ℕ)
    (hi : i < (subst (w k)).length) : w (start w k + i) = (subst (w k)).getD i 0 := by
  rw [block_get hw k i hi, List.getD_eq_getElem]

private theorem window_get {w : ℕ → Fin 16} (hw : IsOmegaLimit subst 0 w) (k j : ℕ)
    (hj : j < (window (w k) (w (k + 1)) (w (k + 2))).length) :
    w (start w k + j) = (window (w k) (w (k + 1)) (w (k + 2))).getD j 0 := by
  have e1 : start w (k + 1) = start w k + (subst (w k)).length := rfl
  have e2 : start w (k + 2) = start w (k + 1) + (subst (w (k + 1))).length := rfl
  simp only [window, List.length_append] at hj ⊢
  by_cases h0 : j < (subst (w k)).length
  · rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ h0,
      block_getD hw k j h0]
  by_cases h1 : j < (subst (w k)).length + (subst (w (k + 1))).length
  · rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by omega),
      ← block_getD hw (k + 1) _ (by omega), e1]
    congr 1
    omega
  · rw [List.getD_append_right _ _ _ _ (by simp; omega), ← block_getD hw (k + 2) _ (by simp; omega),
      e2, e1]
    simp only [List.length_append]
    congr 1
    omega

private theorem start_succ_ge {w : ℕ → Fin 16} (k : ℕ) : start w k + 1 ≤ start w (k + 1) := by
  have := (subst_length (w k)).1
  change start w k + 1 ≤ start w k + _
  omega

private theorem start_ge {w : ℕ → Fin 16} (hw : IsOmegaLimit subst 0 w) (k : ℕ) (hk : 0 < k) :
    k + 1 ≤ start w k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · change 2 ≤ 0 + (subst (w 0)).length
      rw [(limit_zero hw).1]
      decide
    · have := ih hk'
      have := start_succ_ge (w := w) k
      omega

private theorem block_cover {w : ℕ → Fin 16} (m : ℕ) :
    ∃ k o, o < (subst (w k)).length ∧ m = start w k + o := by
  induction m with
  | zero => exact ⟨0, 0, (subst_length _).1, rfl⟩
  | succ m ih =>
    obtain ⟨k, o, ho, rfl⟩ := ih
    by_cases h : o + 1 < (subst (w k)).length
    · exact ⟨k, o + 1, h, by omega⟩
    · refine ⟨k + 1, 0, (subst_length _).1, ?_⟩
      change _ = start w k + (subst (w k)).length + 0
      omega

private theorem triple_mem {w : ℕ → Fin 16} (hw : IsOmegaLimit subst 0 w) (i : ℕ) :
    (w i, w (i + 1), w (i + 2)) ∈ triples := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · obtain ⟨h0, h1, h2⟩ := limit_zero hw
      rw [h0, h1, h2]
      decide
    obtain ⟨k, o, ho, rfl⟩ := block_cover (w := w) i
    have hk : k < start w k + o := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact hi
      · have := start_ge hw k hk
        omega
    have hmem := triples_closed _ (ih k hk) o ho
    have hl : o + 2 < (window (w k) (w (k + 1)) (w (k + 2))).length := by
      have := (subst_length (w (k + 1))).1
      have := (subst_length (w (k + 2))).1
      simp only [window, List.length_append]
      omega
    rwa [window_get hw k o (by omega), show start w k + o + 1 = start w k + (o + 1) by omega,
      window_get hw k (o + 1) (by omega), show start w k + o + 2 = start w k + (o + 2) by omega,
      window_get hw k (o + 2) hl]

private theorem start_count {w : ℕ → Fin 16} (hw : IsOmegaLimit subst 0 w) (k : ℕ) :
    start w (k + 2) + corr (w k) (w (k + 1)) = k + 3 + Nat.count (fun i => code (w i)) k := by
  induction k with
  | zero =>
    obtain ⟨h0, h1, -⟩ := limit_zero hw
    change 0 + (subst (w 0)).length + (subst (w 1)).length + corr (w 0) (w 1) = 3 + 0
    rw [h0, h1]
    decide
  | succ k ih =>
    have hs := (triples_spec _ (triple_mem hw k)).1
    have e : start w (k + 3) = start w (k + 2) + (subst (w (k + 2))).length := rfl
    rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega, Nat.count_succ, e]
    dsimp only at hs ⊢
    split_ifs at hs ⊢ <;> omega

private abbrev isA (w : ℕ → Fin 16) (i : ℕ) : Prop := code (w i) = true

private theorem isA_infinite {w : ℕ → Fin 16}
    (hw : IsOmegaLimit subst 0 w) : (Set.ofPred (isA w)).Infinite := by
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  by_cases h : code (w (a + 1)) = true
  · exact ⟨a + 1, h, by omega⟩
  · exact ⟨a + 2, (triples_spec _ (triple_mem hw (a + 1))).2.2 (by simpa using h), by omega⟩

private noncomputable def lower (w : ℕ → Fin 16) (n : ℕ) : ℕ := Nat.nth (isA w) n + 3

private noncomputable def upper (w : ℕ → Fin 16) (n : ℕ) : ℕ := lower w n + n + 3

private theorem upper_sub {w : ℕ → Fin 16} (hw : IsOmegaLimit subst 0 w) (n : ℕ) :
    upper w n - 3 = start w (Nat.nth (isA w) n + 2) := by
  have hinf := isA_infinite hw
  have hmem := Nat.nth_mem_of_infinite hinf n
  have hc := Nat.count_nth_of_infinite hinf n
  have h := start_count hw (Nat.nth (isA w) n)
  have h0 : corr (w (Nat.nth (isA w) n)) (w (Nat.nth (isA w) n + 1)) = 0 := by
    simp [corr, show code (w (Nat.nth (isA w) n)) = true from hmem]
  change Nat.count (isA w) _ = n at hc
  rw [h0, hc] at h
  unfold upper lower
  omega

private theorem code_lower {w : ℕ → Fin 16} (hw : IsOmegaLimit subst 0 w) (n : ℕ) :
    code (w (lower w n - 3)) = true := by
  simpa [lower] using Nat.nth_mem_of_infinite (isA_infinite hw) n

private theorem code_upper {w : ℕ → Fin 16} (hw : IsOmegaLimit subst 0 w) (n : ℕ) :
    code (w (upper w n - 3)) = false := by
  have hmem : code (w (Nat.nth (isA w) n)) = true := Nat.nth_mem_of_infinite (isA_infinite hw) n
  have hD := (triples_spec _ (triple_mem hw (Nat.nth (isA w) n))).2.1
  dsimp only at hD
  rw [upper_sub hw, ← Nat.add_zero (start w _), block_getD hw _ 0 (subst_length _).1, code_first,
    hD, hmem]
  rfl

private theorem lower_strictMono {w : ℕ → Fin 16}
    (hw : IsOmegaLimit subst 0 w) : StrictMono (lower w) :=
  fun _ _ h => Nat.add_lt_add_right (Nat.nth_strictMono (isA_infinite hw) h) 3

private theorem coords_cover {w : ℕ → Fin 16} (hw : IsOmegaLimit subst 0 w) {m : ℕ} (hm : 3 ≤ m) :
    (∃ n, m = lower w n) ∨ (∃ n, m = upper w n) := by
  by_cases ha : code (w (m - 3)) = true
  · refine Or.inl ⟨Nat.count (isA w) (m - 3), ?_⟩
    rw [lower, Nat.nth_count (p := isA w) ha]
    omega
  obtain ⟨k, o, ho, hk⟩ := block_cover (w := w) (m - 3)
  have hcode : code (w (start w k + o)) = false := by rw [← hk]; simpa using ha
  have hlen := (subst_length (w k)).2
  have ho0 : o = 0 := by
    by_contra hne
    rw [block_getD hw k o ho, show o = 1 by omega, code_second] at hcode
    exact Bool.noConfusion hcode
  subst ho0
  rw [block_getD hw k 0 ho, code_first] at hcode
  have hD : isD (w k) = true := by simpa using hcode
  obtain ⟨h0, h1, -⟩ := limit_zero hw
  obtain ⟨q, rfl⟩ : ∃ q, k = q + 2 := by
    refine ⟨k - 2, ?_⟩
    rcases k with _ | _ | k
    · rw [h0] at hD
      exact absurd hD (by decide)
    · rw [h1] at hD
      exact absurd hD (by decide)
    · omega
  have hq : isA w q := by
    have := (triples_spec _ (triple_mem hw q)).2.1
    dsimp only at this
    change code (w q) = true
    rw [← this]
    exact hD
  refine Or.inr ⟨Nat.count (isA w) q, ?_⟩
  have h := upper_sub hw (Nat.count (isA w) q)
  rw [Nat.nth_count hq] at h
  have hup : 3 ≤ upper w (Nat.count (isA w) q) := by unfold upper; omega
  omega

private theorem mex_eq {w : ℕ → Fin 16}
    (hw : IsOmegaLimit subst 0 w) (n : ℕ) : wythoffMexA 2 n = lower w n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [wythoffMexA]
    let s : Set ℕ := {m | 2 < m ∧ ∀ i : Fin n,
      m ≠ wythoffMexA 2 i ∧ m ≠ wythoffMexA 2 i + i + 2 + 1}
    change sInf s = lower w n
    have hlow (j : ℕ) : 3 ≤ lower w j := by unfold lower; omega
    have hne (j i : ℕ) : lower w j ≠ upper w i := fun heq => by
      have h := code_lower hw j
      rw [heq, code_upper hw] at h
      exact Bool.noConfusion h
    have hmem : lower w n ∈ s := by
      refine ⟨hlow n, fun i => ?_⟩
      rw [ih i i.isLt, show lower w i + (i : ℕ) + 2 + 1 = upper w i by rfl]
      exact ⟨ne_of_gt (lower_strictMono hw i.isLt), hne n i⟩
    have hmin : ∀ m ∈ s, lower w n ≤ m := by
      intro m hm
      rcases coords_cover hw hm.1 with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · by_contra! h
        have hi : i < n := (lower_strictMono hw).lt_iff_lt.mp h
        exact (hm.2 ⟨i, hi⟩).1 (ih i hi).symm
      · by_contra! h
        have hlo : lower w i ≤ upper w i := by unfold upper; omega
        have hi : i < n := (lower_strictMono hw).lt_iff_lt.mp (hlo.trans_lt h)
        exact (hm.2 ⟨i, hi⟩).2 (by rw [ih i hi]; rfl)
    exact le_antisymm (Nat.sInf_le hmem) (hmin _ (Nat.sInf_mem ⟨_, hmem⟩))

end limit

end wythoffTerminal_two_morphic

open wythoffTerminal_two_morphic in
/-- **Morphic coding of the Wythoff mex pairs at level two.** Let $a_n$ be the least integer
$m > 2$ that differs from $a_i$ and $b_i$ for every $i < n$, and let $b_n = a_n + n + 3$, so that
$(a_0, b_0) = (3, 6)$. Let $f_2$ be the morphism on the alphabet $\{0, 1, \dots, 15\}$ given by
$0 \mapsto 0\,1$, $1 \mapsto 2$, $2 \mapsto 3\,4$, $3 \mapsto 5\,6$, $4 \mapsto 7$,
$5 \mapsto 8\,9$, $6 \mapsto 10$, $7 \mapsto 11\,12$, $8 \mapsto 10\,13$, $9 \mapsto 14$,
$10 \mapsto 10\,13$, $11 \mapsto 5\,6$, $12 \mapsto 15$, $13 \mapsto 5$, $14 \mapsto 8\,9$,
$15 \mapsto 11\,12$ and extended to finite words by concatenation, and let $g_2$ send the
letters $3, 5, 7, 10$ to $b$ and every other letter to $a$. Then there is an infinite word
$w = w(0)\,w(1)\,w(2) \cdots$ over this alphabet that is the limit of the iterates $f_2^k(0)$
(each $f_2^k(0)$ is a prefix of $w$, and their lengths are unbounded), and for every such $w$
and every $n \ge 0$, $g_2(w(a_n - 3)) = a$ and $g_2(w(b_n - 3)) = b$.

By Theorem 17 of the source, the pairs $(a_n, b_n)$ and $(b_n, a_n)$ are the non-terminal
P-positions of $K^2$, Wythoff's game in which no move is allowed from a position $(x, y)$ with
$x + y \le 2$; indexing the letters of $w$ from $3$, the letter at $a_n$ is coded $a$ and the
letter at $b_n$ is coded $b$.

Source: Antoine Renard and Michel Rigo, *Variants of Wythoff Game With Terminal Positions
or Blocking Maneuvers*, Journal of Integer Sequences 29 (2026), Article 26.1.6,
Proposition 23 (`jis-2026-26.1.6-prop-23`). -/
public theorem wythoffTerminal_two_morphic (n : ℕ) :
    let f₂ : Fin 16 → List (Fin 16) := ![[0, 1], [2], [3, 4], [5, 6], [7], [8, 9], [10],
      [11, 12], [10, 13], [14], [10, 13], [5, 6], [15], [5], [8, 9], [11, 12]]
    let g₂ : Fin 16 → Bool := fun c => decide (c ∉ ({3, 5, 7, 10} : Finset (Fin 16)))
    (∃ w : ℕ → Fin 16, IsOmegaLimit f₂ 0 w) ∧
      ∀ w : ℕ → Fin 16, IsOmegaLimit f₂ 0 w →
        g₂ (w (wythoffMexA 2 n - 3)) = true ∧ g₂ (w (wythoffMexB 2 n - 3)) = false := by
  change (∃ w : ℕ → Fin 16, IsOmegaLimit subst 0 w) ∧
    ∀ w : ℕ → Fin 16, IsOmegaLimit subst 0 w →
      code (w (wythoffMexA 2 n - 3)) = true ∧ code (w (wythoffMexB 2 n - 3)) = false
  refine ⟨omegaLimit, fun w hw => ?_⟩
  have ha : wythoffMexA 2 n = lower w n := mex_eq hw n
  have hb : wythoffMexB 2 n = upper w n := by rw [wythoffMexB, ha]; rfl
  rw [ha, hb]
  exact ⟨code_lower hw n, code_upper hw n⟩

end MetaMathlibExt
