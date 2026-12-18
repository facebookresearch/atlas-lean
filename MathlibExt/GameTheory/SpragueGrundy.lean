/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.WellFounded
import Mathlib.Order.Lattice.Nat
import Batteries.Data.Nat.Bitwise.Lemmas

/-!
# Sprague–Grundy theory for finite impartial games

## References

- Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*,
  INTEGERS 26 (2026), Article G4, pp. 1–40, Corollary 4 and Lemma 5.
- R. P. Sprague, *Über mathematische Kampfspiele*, Tôhoku Mathematical Journal 41
  (1935–1936), pp. 438–444.
- P. M. Grundy, *Mathematics and games*, Eureka 2 (1939), pp. 6–8.
- Tanya Khovanova and Joshua Xiong, *Nim Fractals*, Journal of Integer Sequences 17
  (2014), Article 14.7.8, Section 1.
-/

@[expose] public section

namespace MetaMathlibExt.SpragueGrundy

/-- **Impartial game.** An impartial game consists of a type of positions, a starting position,
for each position $p$ a finite set of positions reachable from $p$ in one move, and a rank
function assigning a natural number to each position such that every move strictly decreases the
rank: if $q$ is reachable from $p$ in one move, then $\mathrm{rank}(q) < \mathrm{rank}(p)$.

Because the move sets are finite and the rank strictly decreases along moves, every play
terminates and only finitely many positions are reachable from any position, even if the type of
positions is infinite or contains unreachable positions.
-/
structure ImpartialGame where
  Pos : Type
  eqDec : DecidableEq Pos
  moves : Pos → Finset Pos
  rank : Pos → ℕ
  rank_lt : ∀ p q, q ∈ moves p → rank q < rank p
  start : Pos

theorem wfRel (G : ImpartialGame) :
    WellFounded (fun a b => a ∈ G.moves b) := by
  refine Subrelation.wf ?_ (measure G.rank).wf
  intro a b h
  exact G.rank_lt b a h

/-- **P-positions.** In an impartial game $G$, the P-positions are defined by well-founded
recursion along moves: a position $p$ is a P-position if and only if no position reachable from
$p$ in one move is a P-position. Positions that are not P-positions are called N-positions.

Under normal play, where the player unable to move loses, the P-positions are exactly the
positions from which the player to move loses. -/
noncomputable def IsP (G : ImpartialGame) : G.Pos → Prop :=
  (wfRel G).fix fun p ih => ∀ q (h : q ∈ G.moves p), ¬ ih q h

/-- **Sum of impartial games.** The sum $G + H$ of two impartial games $G$ and $H$ is the
impartial game whose positions are the pairs $(a, b)$ of a position $a$ of $G$ and a position $b$
of $H$, and in which a move changes exactly one component: from $(a, b)$ one may move to
$(a', b)$ for any move from $a$ to $a'$ in $G$, or to $(a, b')$ for any move from $b$ to $b'$ in
$H$. Its starting position is the pair of the starting positions of $G$ and $H$, and the rank of
$(a, b)$ is the sum of the ranks of $a$ in $G$ and of $b$ in $H$. -/
noncomputable def gameSum (G H : ImpartialGame) : ImpartialGame :=
  letI := G.eqDec
  letI := H.eqDec
  { Pos := G.Pos × H.Pos
    eqDec := inferInstance
    moves := fun p =>
      (G.moves p.1).image (fun a => (a, p.2)) ∪
        (H.moves p.2).image (fun b => (p.1, b))
    rank := fun p => G.rank p.1 + H.rank p.2
    rank_lt := by
      intro p q h
      simp only [Finset.mem_union, Finset.mem_image] at h
      cases h with
      | inl h1 =>
        obtain ⟨a', ha', heq⟩ := h1
        change (a', p.2) = q at heq
        subst heq
        exact Nat.add_lt_add_right (G.rank_lt p.1 a' ha') _
      | inr h2 =>
        obtain ⟨b', hb', heq⟩ := h2
        change (p.1, b') = q at heq
        subst heq
        exact Nat.add_lt_add_left (H.rank_lt p.2 b' hb') _
    start := (G.start, H.start) }

/-- **Nim heap.** For a natural number $n$, the Nim heap of size $n$ is the impartial game whose
positions are $0, 1, \dots, n$, whose starting position is $n$, and in which a move from $k$ goes
to any $j < k$; the rank of a position is its value. -/
def nimHeap (n : ℕ) : ImpartialGame where
  Pos := Fin (n + 1)
  eqDec := inferInstance
  moves := fun k => Finset.univ.filter (fun j => j.val < k.val)
  rank := fun k => k.val
  rank_lt := by
    intro k j h
    simpa using h
  start := ⟨n, Nat.lt_succ_self n⟩

/-- **Equivalence of impartial games.** Two impartial games $G$ and $H$ are equivalent when no
third game tells them apart as summands: for every impartial game $K$, the starting position of
the sum $G + K$ is a P-position if and only if the starting position of the sum $H + K$ is a
P-position. The starting position of a sum is the pair of the starting positions of its summands. -/
noncomputable def Equiv (G H : ImpartialGame) : Prop :=
  ∀ K : ImpartialGame,
    IsP (gameSum G K) (G.start, K.start) ↔
      IsP (gameSum H K) (H.start, K.start)

/-- **Recursive characterization of P-positions.** In an impartial game $G$, a position $p$ is a
P-position if and only if every position reachable from $p$ in one move is not a P-position. -/
theorem isP_iff (G : ImpartialGame) (p : G.Pos) :
    IsP G p ↔ ∀ q (_ : q ∈ G.moves p), ¬ IsP G q := by
  unfold IsP
  rw [WellFounded.fix_eq]

private noncomputable def mex (s : Finset ℕ) : ℕ := Nat.find (Infinite.exists_notMem_finset s)

private theorem mex_not_mem (s : Finset ℕ) : mex s ∉ s :=
  Nat.find_spec (Infinite.exists_notMem_finset s)

private theorem mex_le_of_not_mem (s : Finset ℕ) {m : ℕ} (h : m ∉ s) : mex s ≤ m :=
  Nat.find_min' (Infinite.exists_notMem_finset s) h

private theorem mem_of_lt_mex (s : Finset ℕ) {m : ℕ} (h : m < mex s) : m ∈ s := by
  by_contra hc
  exact absurd (mex_le_of_not_mem s hc) (not_le_of_gt h)

private theorem mex_empty : mex ∅ = 0 :=
  Nat.le_zero.mp (mex_le_of_not_mem _ (Finset.notMem_empty 0))

private theorem mex_range (n : ℕ) : mex (Finset.range n) = n := by
  apply Nat.le_antisymm
  · apply mex_le_of_not_mem
    rw [Finset.mem_range]
    exact Nat.lt_irrefl n
  · by_contra hle
    have hlt : mex (Finset.range n) < n := Nat.lt_of_not_ge hle
    have hmem : mex (Finset.range n) ∈ Finset.range n :=
      Finset.mem_range.mpr hlt
    exact mex_not_mem _ hmem

private noncomputable def grundy (G : ImpartialGame) : G.Pos → ℕ :=
  (wfRel G).fix fun p ih =>
    mex ((G.moves p).attach.image (fun x => ih x.val x.property))

private theorem grundy_eq (G : ImpartialGame) (p : G.Pos) :
    grundy G p =
      mex ((G.moves p).attach.image (fun x : { q // q ∈ G.moves p } => grundy G x.val)) := by
  unfold grundy
  rw [WellFounded.fix_eq]

private theorem exists_move_with_grundy (G : ImpartialGame) (p : G.Pos) {m : ℕ}
    (h : m < grundy G p) :
    ∃ q ∈ G.moves p, grundy G q = m := by
  have hmem : m ∈ ((G.moves p).attach.image
      (fun x : { q // q ∈ G.moves p } => grundy G x.val)) :=
    mem_of_lt_mex _ (grundy_eq G p ▸ h)
  rw [Finset.mem_image] at hmem
  obtain ⟨x, _, hxeq⟩ := hmem
  exact ⟨x.val, x.property, hxeq⟩

private theorem grundy_ne_of_mem (G : ImpartialGame) {p q : G.Pos}
    (h : q ∈ G.moves p) : grundy G q ≠ grundy G p := by
  intro heq
  have hmem : grundy G p ∈ ((G.moves p).attach.image
      (fun x : { qq // qq ∈ G.moves p } => grundy G x.val)) := by
    rw [← heq]
    exact Finset.mem_image.mpr ⟨⟨q, h⟩, Finset.mem_attach _ _, rfl⟩
  exact mex_not_mem _ (grundy_eq G p ▸ hmem)

private theorem nim_grundy_aux (n : ℕ) (v : ℕ) (k : Fin (n + 1)) (hk : k.val ≤ v) :
    grundy (nimHeap n) k = k.val := by
  induction v using Nat.strong_induction_on generalizing k with
  | _ v ih =>
    have himage_eq_range : ((nimHeap n).moves k).attach.image
        (fun x : { q // q ∈ (nimHeap n).moves k } => grundy (nimHeap n) x.val) =
        Finset.range k.val := by
      ext w
      simp only [Finset.mem_image, Finset.mem_attach, true_and,
        Finset.mem_range]
      constructor
      · rintro ⟨x, hx⟩
        have hmemFin : (x.val : Fin (n + 1)) ∈
            Finset.univ.filter (fun j : Fin (n + 1) => j.val < k.val) :=
          x.property
        have hmem := (Finset.mem_filter.mp hmemFin).2
        have hlt : (x.val : Fin (n + 1)).val < v :=
          Nat.lt_of_lt_of_le hmem hk
        have hgx : grundy (nimHeap n) (x.val : Fin (n + 1)) = (x.val : Fin (n + 1)).val :=
          ih _ hlt (x.val : Fin (n + 1)) (Nat.le_refl _)
        have hxw : (x.val : Fin (n + 1)).val = w := hgx.symm.trans hx
        rw [← hxw]
        exact hmem
      · intro hw
        have hkle : k.val ≤ n := Nat.le_of_lt_succ k.isLt
        have hlt : w < n + 1 := Nat.lt_of_lt_of_le hw (Nat.le_succ_of_le hkle)
        let j : Fin (n + 1) := ⟨w, hlt⟩
        have hmemFin : j ∈ Finset.univ.filter (fun j : Fin (n + 1) => j.val < k.val) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
        have hjmem : j ∈ (nimHeap n).moves k := hmemFin
        refine ⟨⟨j, hjmem⟩, ?_⟩
        have hgj : grundy (nimHeap n) j = (j : Fin (n + 1)).val :=
          ih _ (Nat.lt_of_lt_of_le hw hk) j (Nat.le_refl _)
        have hjw : (j : Fin (n + 1)).val = w := rfl
        rw [hjw] at hgj
        exact hgj
    have hge := grundy_eq (nimHeap n) k
    rw [hge, himage_eq_range, mex_range]

private theorem nim_grundy (n : ℕ) (k : Fin (n + 1)) :
    grundy (nimHeap n) k = k.val :=
  nim_grundy_aux n k.val k (Nat.le_refl _)

private theorem sum_mem_left (G H : ImpartialGame) (a : G.Pos) (b : H.Pos)
    (a' : G.Pos) (h : a' ∈ G.moves a) :
    ((a', b) : (gameSum G H).Pos) ∈
      (gameSum G H).moves ((a, b) : (gameSum G H).Pos) := by
  let := G.eqDec
  let := H.eqDec
  change ((a', b) : G.Pos × H.Pos) ∈
    (G.moves a).image (fun a_1 => (a_1, b)) ∪
      (H.moves b).image (fun b_1 => (a, b_1))
  apply Finset.mem_union.mpr
  left
  exact Finset.mem_image.mpr ⟨a', h, rfl⟩

private theorem sum_mem_right (G H : ImpartialGame) (a : G.Pos) (b : H.Pos)
    (b' : H.Pos) (h : b' ∈ H.moves b) :
    ((a, b') : (gameSum G H).Pos) ∈
      (gameSum G H).moves ((a, b) : (gameSum G H).Pos) := by
  let := G.eqDec
  let := H.eqDec
  change ((a, b') : G.Pos × H.Pos) ∈
    (G.moves a).image (fun a_1 => (a_1, b)) ∪
      (H.moves b).image (fun b_1 => (a, b_1))
  apply Finset.mem_union.mpr
  right
  exact Finset.mem_image.mpr ⟨b', h, rfl⟩

/-- **Options in a sum of impartial games.** Let $G$ and $H$ be impartial games and let $a$ and
$b$ be positions of $G$ and $H$, respectively. A position $q$ of $G + H$ is an option of $(a, b)$
if and only if $q = (a', b)$ for some option $a'$ of $a$ in $G$, or $q = (a, b')$ for some option
$b'$ of $b$ in $H$.

Source: Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*,
INTEGERS 26 (2026), Article G4, Section 1.5 (the sum of games). -/
theorem mem_gameSum_moves_iff (G H : ImpartialGame) (a : G.Pos) (b : H.Pos)
    (q : (gameSum G H).Pos) :
    q ∈ (gameSum G H).moves ((a, b) : (gameSum G H).Pos) ↔
      (∃ a', ∃ _ : a' ∈ G.moves a, q = ((a', b) : (gameSum G H).Pos)) ∨
      (∃ b', ∃ _ : b' ∈ H.moves b, q = ((a, b') : (gameSum G H).Pos)) := by
  constructor
  · intro h
    let := (gameSum G H).eqDec
    have hdisj := Finset.mem_union.mp h
    cases hdisj with
    | inl hl =>
      obtain ⟨a', ha', heq⟩ := Finset.mem_image.mp hl
      exact Or.inl ⟨a', ha', heq.symm⟩
    | inr hr =>
      obtain ⟨b', hb', heq⟩ := Finset.mem_image.mp hr
      exact Or.inr ⟨b', hb', heq.symm⟩
  · rintro (⟨a', ha', rfl⟩ | ⟨b', hb', rfl⟩)
    · exact sum_mem_left G H a b a' ha'
    · exact sum_mem_right G H a b b' hb'

private theorem IsP_sum_unfold (G H : ImpartialGame) (a : G.Pos) (b : H.Pos) :
    IsP (gameSum G H) ((a, b) : (gameSum G H).Pos) ↔
      ∀ q (_ : q ∈ (gameSum G H).moves ((a, b) : (gameSum G H).Pos)),
        ¬ IsP (gameSum G H) q :=
  isP_iff _ _

private theorem isP_sum_iff_aux (G H : ImpartialGame) (t : ℕ) (a : G.Pos) (b : H.Pos)
    (hle : G.rank a + H.rank b ≤ t) :
    IsP (gameSum G H) ((a, b) : (gameSum G H).Pos) ↔
      (grundy G a ^^^ grundy H b = 0) := by
  induction t using Nat.strong_induction_on generalizing a b with
  | _ t ih =>
    have option_isP_iff_xor_eq_zero : ∀ (q : (gameSum G H).Pos)
        (_ : q ∈ (gameSum G H).moves ((a, b) : (gameSum G H).Pos)),
        IsP (gameSum G H) q ↔ grundy G q.1 ^^^ grundy H q.2 = 0 := by
      intro q hq
      have hlt : G.rank q.1 + H.rank q.2 < t :=
        Nat.lt_of_lt_of_le ((gameSum G H).rank_lt (a, b) q hq) hle
      exact ih _ hlt q.1 q.2 (Nat.le_refl _)
    rw [IsP_sum_unfold]
    constructor
    · intro hall
      by_contra hne
      have hxy : grundy G a ≠ grundy H b := by
        intro heq
        apply hne
        rw [heq, Nat.xor_self]
      have htri := lt_trichotomy (grundy G a) (grundy H b)
      cases htri with
      | inl hlt =>
        obtain ⟨b', hb', hgb⟩ := exists_move_with_grundy H b hlt
        have hq := sum_mem_right G H a b b' hb'
        have hxor0 : grundy G a ^^^ grundy H b' = 0 := by
          rw [hgb, Nat.xor_self]
        have hP : IsP (gameSum G H) ((a, b') : (gameSum G H).Pos) :=
          (option_isP_iff_xor_eq_zero _ hq).mpr hxor0
        exact hall _ hq hP
      | inr hrest =>
        cases hrest with
        | inl heq => exact hxy heq
        | inr hgt =>
          obtain ⟨a', ha', hga⟩ := exists_move_with_grundy G a hgt
          have hq := sum_mem_left G H a b a' ha'
          have hxor0 : grundy G a' ^^^ grundy H b = 0 := by
            rw [hga, Nat.xor_self]
          have hP : IsP (gameSum G H) ((a', b) : (gameSum G H).Pos) :=
            (option_isP_iff_xor_eq_zero _ hq).mpr hxor0
          exact hall _ hq hP
    · intro hxor q hq hP
      have hq0 := (option_isP_iff_xor_eq_zero q hq).mp hP
      have hc := (mem_gameSum_moves_iff G H a b q).mp hq
      cases hc with
      | inl hl =>
        obtain ⟨a', ha', heq⟩ := hl
        rw [heq] at hq0
        have ha0 : grundy G a' ^^^ grundy H b = 0 := hq0
        have hea : grundy G a' = grundy H b := Nat.xor_eq_zero_iff.mp ha0
        have hxx : grundy G a = grundy H b := Nat.xor_eq_zero_iff.mp hxor
        have hne : grundy G a' ≠ grundy G a := grundy_ne_of_mem G ha'
        exact hne (hea.trans hxx.symm)
      | inr hr =>
        obtain ⟨b', hb', heq⟩ := hr
        rw [heq] at hq0
        have hb0 : grundy G a ^^^ grundy H b' = 0 := hq0
        have heb : grundy G a = grundy H b' := Nat.xor_eq_zero_iff.mp hb0
        have hxx : grundy G a = grundy H b := Nat.xor_eq_zero_iff.mp hxor
        have hne : grundy H b' ≠ grundy H b := grundy_ne_of_mem H hb'
        exact hne (heb.symm.trans hxx)

private theorem isP_sum_iff (G H : ImpartialGame) (a : G.Pos) (b : H.Pos) :
    IsP (gameSum G H) ((a, b) : (gameSum G H).Pos) ↔
      (grundy G a ^^^ grundy H b = 0) :=
  isP_sum_iff_aux G H _ a b (Nat.le_refl _)

/-- **Sprague–Grundy theorem.** Every impartial game $G$ is equivalent to a Nim heap: there is a
natural number $n$ such that $G$ is equivalent to the Nim heap of size $n$.

Source: Tanya Khovanova and Joshua Xiong, "Nim Fractals", Journal of Integer
Sequences 17 (2014), lines 101–105,
https://cs.uwaterloo.ca/journals/JIS/VOL17/Khovanova/khova6.tex ;
complete SHA-256 `6f8be9d461ff98b5a7c878830eb169e69ba8dd7540948d9149527fdb5ca7783a`;
normalized span SHA-256 `2228effe253846e7f994ee9ae1695b5a830e5686148e5d9287d1b04eae55fec6`.
Its cited original references: Grundy, Eureka 2 (1939), 6–8, reprinted 27 (1964),
9–11; Sprague, Tôhoku Math. Journal 41 (1935–1936), 438–444.

Proves `Wanted` entry `sprague_grundy`.
-/
theorem sprague_grundy (G : ImpartialGame) :
    ∃ n : ℕ, Equiv G (nimHeap n) := by
  refine ⟨grundy G G.start, fun K => ?_⟩
  have hG := isP_sum_iff G K G.start K.start
  have hN := isP_sum_iff (nimHeap (grundy G G.start)) K
    ((nimHeap (grundy G G.start)).start) K.start
  have hnim : grundy (nimHeap (grundy G G.start))
      ((nimHeap (grundy G G.start)).start) = grundy G G.start := by
    have h := nim_grundy (grundy G G.start) ((nimHeap (grundy G G.start)).start)
    exact h
  rw [hnim] at hN
  exact hG.trans hN.symm

end MetaMathlibExt.SpragueGrundy

namespace MetaMathlibExt

open SpragueGrundy

/-- **Equivalence of impartial games via their sum.** Two finite impartial games $G$ and $H$ are
equivalent if and only if their sum $G + H$ is a P-position, that is, the position of $G + H$ in
which both $G$ and $H$ are at their starting positions is a P-position.

Source: Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*,
INTEGERS 26 (2026), Article G4, Lemma 5 (`integers-2026-G4-lem-5`). -/
theorem impartialGame_equiv_iff_isP_gameSum (G H : ImpartialGame) :
    Equiv G H ↔ IsP (gameSum G H) ((G.start, H.start) : (gameSum G H).Pos) := by
  constructor
  · intro hEquiv
    exact (hEquiv H).mpr ((isP_sum_iff H H _ _).mpr (Nat.xor_self _))
  · intro hP
    have hGH : grundy G G.start = grundy H H.start :=
      Nat.xor_eq_zero_iff.mp ((isP_sum_iff G H _ _).mp hP)
    intro K
    rw [isP_sum_iff, isP_sum_iff, hGH]

private theorem equiv_nimHeap_iff_grundy_eq (G : ImpartialGame) (n : ℕ) :
    Equiv G (nimHeap n) ↔ grundy G G.start = n := by
  have hnim : grundy (nimHeap n) (nimHeap n).start = n :=
    nim_grundy n (nimHeap n).start
  rw [impartialGame_equiv_iff_isP_gameSum, isP_sum_iff, hnim, Nat.xor_eq_zero_iff]

/-- **Mex rule for Sprague–Grundy values.** Let $G$ be a finite impartial game and $n$ a natural
number such that $G$ is equivalent to the Nim heap $*n$, that is, $G$ has Sprague–Grundy value
$n$. For a move from the start position of $G$ to a position $q$, write $G_q$ for the game $G$
started at $q$. Then no $G_q$ is equivalent to $*n$, and for every natural number $m < n$ some
$G_q$ is equivalent to $*m$. That is, the Sprague–Grundy value of $G$ is the mex of the
Sprague–Grundy values of the games $G_q$.

Source: Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*,
INTEGERS 26 (2026), Article G4, Corollary 4 (`integers-2026-G4-cor-4`). -/
theorem spragueGrundyValue_eq_mex_options (G : ImpartialGame) (n : ℕ)
    (hG : Equiv G (nimHeap n)) :
    (∀ q ∈ G.moves G.start, ¬ Equiv { G with start := q } (nimHeap n)) ∧
      ∀ m < n, ∃ q ∈ G.moves G.start, Equiv { G with start := q } (nimHeap m) := by
  have hstart := (equiv_nimHeap_iff_grundy_eq G n).mp hG
  have hoption (q : G.Pos) (m : ℕ) :
      Equiv { G with start := q } (nimHeap m) ↔ grundy G q = m :=
    -- The recursion depends only on the move relation, so changing the start is definitional.
    equiv_nimHeap_iff_grundy_eq { G with start := q } m
  constructor
  · intro q hq heq
    exact grundy_ne_of_mem G hq ((hoption q n).mp heq |>.trans hstart.symm)
  · intro m hm
    obtain ⟨q, hq, hqm⟩ := exists_move_with_grundy G G.start (hstart.symm ▸ hm)
    exact ⟨q, hq, (hoption q m).mpr hqm⟩

end MetaMathlibExt
