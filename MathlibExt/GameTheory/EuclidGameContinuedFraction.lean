/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Rat.Defs
public import MathlibExt.GameTheory.EuclidGameCalkinWilf
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Rat.Lemmas

/-!
# Continued fractions and optimal Euclid play

Exchanging the two entries of a pair of natural numbers keeps its row of the Calkin–Wilf tree
(`swap_mem_calkinWilfRow_iff`) and its Smith remoteness in Euclid (`euclidRemoteness_swap`), and
a pair lies in at most one row (`eq_of_mem_calkinWilfRow`). For $0 < b \le a$ and $c \ge 1$, so
that $(ca + b)/a = c + 1/(a/b)$, the remoteness of $(ca + b, a)$ is one more than the remoteness $r$
of $(a, b)$ when $c = 1$ or $r$ is even, and two more when $c \ge 2$ and $r$ is odd
(`euclidRemoteness_mul_add`).

So for a nonempty list $[a_0, \dots, a_r]$ of positive partial quotients, reading the continued
fraction from the right computes the remoteness of its position. The position of a continued
fraction $[a_0, \dots, a_r]$ with $a_1, \dots, a_r$ positive and $a_0 + \dots + a_r \ge 1$ lies in
row $a_0 + \dots + a_r - 1$ (`continued_fraction_mem_calkinWilfRow`). Hence, for $n \ge 1$, the
remoteness of the position of $[1^{n-1}, 2]$ equals the index of its row, that of $[1^{n-1}, 3]$
is less than the index of its row, and for $1 \le i \le n - 2$ that of $[1^i, 2, 1^{n-2-i}, 2]$
equals the index of its row when $i \equiv n \pmod 2$ and is less than it otherwise
(`continued_fraction_max_remoteness`).

## References

* Michael A. Jones and Brittany C. Ohlinger, *Self-Similar Structure of P-Positions
  of the Game Euclid*, The Fibonacci Quarterly 62 (1) (2024), pp. 15–28, Section 3 and
  Section 6 (pp. 26–27), Proposition 6.6.
* N. Calkin and H. S. Wilf, *Recounting the rationals*, The American Mathematical Monthly
  107 (4) (2000), pp. 360–363 (as recalled by Jones and Ohlinger, Section 3).
* S. Hofmann, G. Schuster, and J. Steuding, *Euclid, Calkin & Wilf—playing with rationals*,
  Elemente der Mathematik 63 (3) (2008), pp. 109–117 (as recalled by Jones and Ohlinger,
  Section 6).
* C. A. B. Smith, *Graphs and composite games*, Journal of Combinatorial Theory 1 (1)
  (1966), pp. 51–81 (remoteness).
* The proofs of `swap_mem_calkinWilfRow_iff` and `euclidRemoteness_swap`, with their private
  lemmas `swap_mem_calkinWilfRow` and `swap_mem_euclidMoves`, are adapted from #15363
  (https://github.com/facebookresearch/atlas-lean/pull/15363), specifically
  `calkinWilfRow_mem_swap`, `euclidGame_mem_moves_swap` and `euclid_smithRemoteness_swap` in its
  module `MathlibExt.GameTheory.EuclidGameGoldenRemotenessSymm`.
-/

namespace MetaMathlibExt

open SpragueGrundy

-- Adapted from `calkinWilfRow_mem_swap` in #15363.
private theorem swap_mem_calkinWilfRow {k : ℕ} {p : ℕ × ℕ} (hp : p ∈ calkinWilfRow k) :
    p.swap ∈ calkinWilfRow k := by
  induction k generalizing p with
  | zero => simpa [calkinWilfRow, Prod.ext_iff, and_comm] using hp
  | succ k ih =>
    rw [calkinWilfRow, List.mem_flatMap] at hp ⊢
    obtain ⟨⟨a, b⟩, hab, hp⟩ := hp
    refine ⟨(b, a), ih hab, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
    rcases hp with rfl | rfl
    · right
      simp [Nat.add_comm]
    · left
      simp [Nat.add_comm]

/-- **Swapping the entries keeps a pair's Calkin–Wilf row.** For natural numbers $a$, $b$ and
$k$, the pair $(b, a)$ lies in row $k$ of the Calkin–Wilf tree if and only if the pair $(a, b)$
does.

Source: Michael A. Jones and Brittany C. Ohlinger, *Self-Similar Structure of P-Positions
of the Game Euclid*, The Fibonacci Quarterly 62.1 (2024), Section 3, which relates $m/n$ and
$n/m$ by the symmetry of the tree; the proof is adapted from `calkinWilfRow_mem_swap` in #15363
(https://github.com/facebookresearch/atlas-lean/pull/15363). -/
public theorem swap_mem_calkinWilfRow_iff {a b k : ℕ} :
    (b, a) ∈ calkinWilfRow k ↔ (a, b) ∈ calkinWilfRow k :=
  ⟨fun h => swap_mem_calkinWilfRow h, fun h => swap_mem_calkinWilfRow h⟩

/-- **A pair lies in at most one Calkin–Wilf row.** For natural numbers $k$ and $k'$ and a pair
$p$ of natural numbers, if $p$ lies in row $k$ and in row $k'$ of the Calkin–Wilf tree, then
$k = k'$.

Source: Michael A. Jones and Brittany C. Ohlinger, *Self-Similar Structure of P-Positions
of the Game Euclid*, The Fibonacci Quarterly 62.1 (2024), Section 3, recalling from N. Calkin
and H. S. Wilf, *Recounting the rationals*, Amer. Math. Monthly 107.4 (2000), 360–363, that every
positive rational number appears exactly once in the tree. -/
public theorem eq_of_mem_calkinWilfRow {k k' : ℕ} {p : ℕ × ℕ} (h : p ∈ calkinWilfRow k)
    (h' : p ∈ calkinWilfRow k') : k = k' := by
  induction k generalizing k' p with
  | zero =>
    cases k' with
    | zero => rfl
    | succ k' =>
      simp only [calkinWilfRow, List.mem_singleton] at h
      subst h
      obtain ⟨q, hq, hc⟩ := List.mem_flatMap.mp h'
      have := calkinWilfRow_pos hq
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hc
      omega
  | succ k ih =>
    cases k' with
    | zero =>
      simp only [calkinWilfRow, List.mem_singleton] at h'
      subst h'
      obtain ⟨q, hq, hc⟩ := List.mem_flatMap.mp h
      have := calkinWilfRow_pos hq
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hc
      omega
    | succ k' =>
      obtain ⟨q, hq, hc⟩ := List.mem_flatMap.mp h
      obtain ⟨q', hq', hc'⟩ := List.mem_flatMap.mp h'
      have h₁ := calkinWilfRow_pos hq
      have h₂ := calkinWilfRow_pos hq'
      -- The parent of a vertex is determined by the vertex, so both rows have the same parent.
      have hqq : q = q' := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc hc'
        rcases hc with rfl | rfl <;> rcases hc' with he | he <;>
          simp only [Prod.mk.injEq] at he <;> ext <;> omega
      subst hqq
      rw [ih hq hq']

-- Exchanging the piles maps the moves from a pair onto the moves from the swapped pair.
-- Adapted from `euclidGame_mem_moves_swap` in #15363.
private theorem swap_mem_euclidMoves {p q : ℕ × ℕ} (hq : q ∈ euclidMoves p) :
    q.swap ∈ euclidMoves p.swap := by
  obtain ⟨a, b⟩ := p
  rcases mem_euclidMoves_iff.mp hq with ⟨hb, j, hj, hlt, rfl⟩ | ⟨ha, j, hj, hlt, rfl⟩
  · exact mem_euclidMoves_iff.mpr (Or.inr ⟨hb, j, hj, hlt, rfl⟩)
  · exact mem_euclidMoves_iff.mpr (Or.inl ⟨ha, j, hj, hlt, rfl⟩)

/-- **Swapping the piles keeps the Euclid remoteness.** For natural numbers $a$ and $b$, the
Smith remoteness of the position $(b, a)$ of Euclid equals that of the position $(a, b)$.

Source: the symmetry of Euclid under exchanging the piles that Michael A. Jones and Brittany C.
Ohlinger, *Self-Similar Structure of P-Positions of the Game Euclid*, The Fibonacci Quarterly
62.1 (2024), use for Corollary 6.4; the proof is adapted from `euclidGame_mem_moves_swap` and
`euclid_smithRemoteness_swap` in #15363
(https://github.com/facebookresearch/atlas-lean/pull/15363). -/
public theorem euclidRemoteness_swap (a b : ℕ) :
    euclidRemoteness (b, a) = euclidRemoteness (a, b) := by
  suffices h : ∀ p : ℕ × ℕ, euclidRemoteness p.swap = euclidRemoteness p from h (a, b)
  intro p
  induction p using (wfRel euclidGame).induction with
  | h p ih =>
    -- The recursion only sees the set of remotenesses of the moves.
    have hvalues : (euclidMoves p.swap).image euclidRemoteness =
        (euclidMoves p).image euclidRemoteness := by
      ext r
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨⟨u, v⟩, hq, rfl⟩
        obtain ⟨x, y⟩ := p
        have hq' : (v, u) ∈ euclidMoves (x, y) := swap_mem_euclidMoves hq
        exact ⟨(v, u), hq', (ih _ hq').symm⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q.swap, swap_mem_euclidMoves hq, ih _ hq⟩
    rw [euclidRemoteness_eq p.swap, euclidRemoteness_eq p, hvalues]

-- Smith remoteness is one more than an even option value that no even option value undercuts.
private theorem smithRemoteness_eq_of_even {G : ImpartialGame} {p q : G.Pos}
    (hq : q ∈ G.moves p) (he : Even (smithRemoteness G q))
    (hmin : ∀ q' ∈ G.moves p, Even (smithRemoteness G q') →
      smithRemoteness G q ≤ smithRemoteness G q') :
    smithRemoteness G p = smithRemoteness G q + 1 := by
  have hmem : smithRemoteness G q ∈ ((G.moves p).image (smithRemoteness G)).filter Even :=
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hq, he⟩
  have hle : smithRemoteness G q ≤
      (((G.moves p).image (smithRemoteness G)).filter Even).min' ⟨_, hmem⟩ := by
    refine Finset.le_min' _ _ _ fun y hy => ?_
    obtain ⟨hy, hye⟩ := Finset.mem_filter.mp hy
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hy
    exact hmin q' hq' hye
  rw [smithRemoteness_eq G p, dite_eq_left ⟨_, hmem⟩,
    le_antisymm (Finset.min'_le _ _ hmem) hle, Nat.add_comm]

-- With no even option value, Smith remoteness is one more than the largest option value.
private theorem smithRemoteness_eq_of_odd {G : ImpartialGame} {p q : G.Pos}
    (hq : q ∈ G.moves p) (hodd : ∀ q' ∈ G.moves p, ¬Even (smithRemoteness G q'))
    (hmax : ∀ q' ∈ G.moves p, smithRemoteness G q' ≤ smithRemoteness G q) :
    smithRemoteness G p = smithRemoteness G q + 1 := by
  have hE : ¬(((G.moves p).image (smithRemoteness G)).filter Even).Nonempty := by
    rintro ⟨y, hy⟩
    obtain ⟨hy, hye⟩ := Finset.mem_filter.mp hy
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hy
    exact hodd q' hq' hye
  have hmem := Finset.mem_image_of_mem (smithRemoteness G) hq
  have hle : ((G.moves p).image (smithRemoteness G)).max' ⟨_, hmem⟩ ≤ smithRemoteness G q := by
    refine Finset.max'_le _ _ _ fun y hy => ?_
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hy
    exact hmax q' hq'
  rw [smithRemoteness_eq G p, dite_eq_right hE, dite_eq_left ⟨_, hmem⟩,
    le_antisymm hle (Finset.le_max' _ _ hmem), Nat.add_comm]

-- For `0 < b ≤ a` and `c ≥ 1`, the moves from `(c * a + b, a)` go to `(c' * a + b, a)`, `c' < c`.
private theorem mem_euclidMoves_mul_add {a b c : ℕ} (hb : 0 < b) (hba : b ≤ a) (hc : 1 ≤ c)
    {q : ℕ × ℕ} : q ∈ euclidMoves (c * a + b, a) ↔ ∃ c' < c, q = (c' * a + b, a) := by
  rw [mem_euclidMoves_iff]
  constructor
  · rintro (⟨-, j, hj, hlt, rfl⟩ | ⟨-, j, hj, hlt, -⟩)
    · have hjc : j ≤ c := by
        by_contra hjc
        have hmul : (c + 1) * a ≤ j * a := Nat.mul_le_mul_right a (by omega)
        rw [Nat.add_one_mul] at hmul
        omega
      have hsub : (c - j) * a = c * a - j * a := Nat.sub_mul c j a
      have hle : j * a ≤ c * a := Nat.mul_le_mul_right a hjc
      exact ⟨c - j, by omega, by rw [hsub]; exact Prod.ext (by dsimp only; omega) rfl⟩
    · have h₁ : c * a + b ≤ j * (c * a + b) := Nat.le_mul_of_pos_left _ hj
      have h₂ : a ≤ c * a := Nat.le_mul_of_pos_left a hc
      omega
  · rintro ⟨c', hc', rfl⟩
    have hsub : (c - c') * a = c * a - c' * a := Nat.sub_mul c c' a
    have hle : c' * a ≤ c * a := Nat.mul_le_mul_right a hc'.le
    refine Or.inl ⟨by omega, c - c', by omega, ?_, ?_⟩
    · rw [hsub]
      omega
    · rw [hsub]
      exact Prod.ext (by dsimp only; omega) rfl

/-- **Euclid remoteness after prepending a partial quotient.** Let $a$, $b$ and $c$ be natural
numbers with $0 < b \le a$ and $c \ge 1$, so that $(ca + b)/a = c + 1/(a/b)$, and let $r$ be the
Smith remoteness of the position $(a, b)$ of Euclid. Then the Smith remoteness of the position
$(ca + b, a)$ is $r + 1$ when $c = 1$ or $r$ is even, and $r + 2$ when $c \ge 2$ and $r$ is odd.

Source: derived here. -/
public theorem euclidRemoteness_mul_add {a b c : ℕ} (hb : 0 < b) (hba : b ≤ a) (hc : 1 ≤ c) :
    euclidRemoteness (c * a + b, a) =
      if c = 1 ∨ Even (euclidRemoteness (a, b)) then euclidRemoteness (a, b) + 1
      else euclidRemoteness (a, b) + 2 := by
  set r := euclidRemoteness (a, b) with hr
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    have hmoves (q : ℕ × ℕ) :
        q ∈ euclidGame.moves (c * a + b, a) ↔ ∃ c' < c, q = (c' * a + b, a) :=
      mem_euclidMoves_mul_add hb hba hc
    -- The move that subtracts every copy of `a` reaches `(b, a)`, whose remoteness is `r`.
    have hval (c' : ℕ) (hc' : c' < c) :
        euclidRemoteness (c' * a + b, a) =
          if c' = 0 then r else if c' = 1 ∨ Even r then r + 1 else r + 2 := by
      rcases Nat.eq_zero_or_pos c' with rfl | hpos
      · rw [ite_eq_left rfl, Nat.zero_mul, Nat.zero_add, hr, euclidRemoteness_swap]
      · rw [ite_eq_right hpos.ne', ih c' hc' hpos]
    have h₀ : (b, a) ∈ euclidGame.moves (c * a + b, a) :=
      (hmoves _).2 ⟨0, by omega, by rw [Nat.zero_mul, Nat.zero_add]⟩
    have hr₀ : smithRemoteness euclidGame (b, a) = r := by
      simpa using hval 0 (by omega)
    change smithRemoteness euclidGame (c * a + b, a) = _
    rcases Nat.lt_or_ge c 2 with hc1 | hc2
    · -- With `c = 1` the only move is to `(b, a)`.
      obtain rfl : c = 1 := by omega
      rw [ite_eq_left (Or.inl rfl), ← hr₀]
      have honly (q : ℕ × ℕ) (hq : q ∈ euclidGame.moves (1 * a + b, a)) : q = (b, a) := by
        obtain ⟨c', hc', rfl⟩ := (hmoves q).1 hq
        obtain rfl : c' = 0 := by omega
        rw [Nat.zero_mul, Nat.zero_add]
      by_cases he : Even r
      · refine smithRemoteness_eq_of_even h₀ (hr₀ ▸ he) fun q hq _ => ?_
        rw [honly q hq]
      · refine smithRemoteness_eq_of_odd h₀ (fun q hq => ?_) fun q hq => ?_
        · rw [honly q hq, hr₀]
          exact he
        · rw [honly q hq]
    · have hc1 : c ≠ 1 := by omega
      by_cases he : Even r
      · -- The move to `(b, a)` has the least even remoteness: the others have `r + 1`.
        rw [ite_eq_left (Or.inr he), ← hr₀]
        refine smithRemoteness_eq_of_even h₀ (hr₀ ▸ he) fun q hq hqe => ?_
        obtain ⟨c', hc', rfl⟩ := (hmoves q).1 hq
        rw [hr₀]
        change Even (euclidRemoteness (c' * a + b, a)) at hqe
        change r ≤ euclidRemoteness (c' * a + b, a)
        rw [hval c' hc'] at hqe ⊢
        split_ifs at hqe ⊢ <;> omega
      · -- The move to `(a + b, a)` reaches the even remoteness `r + 1`; the others are odd.
        rw [ite_eq_right (by tauto)]
        have h₁ : (1 * a + b, a) ∈ euclidGame.moves (c * a + b, a) :=
          (hmoves _).2 ⟨1, by omega, rfl⟩
        have hr₁ : smithRemoteness euclidGame (1 * a + b, a) = r + 1 := by
          simpa using hval 1 (by omega)
        rw [show r + 2 = r + 1 + 1 by omega, ← hr₁]
        refine smithRemoteness_eq_of_even h₁ (by rw [hr₁]; exact (Nat.even_add_one).2 he)
          fun q hq hqe => ?_
        obtain ⟨c', hc', rfl⟩ := (hmoves q).1 hq
        rw [hr₁]
        change Even (euclidRemoteness (c' * a + b, a)) at hqe
        change r + 1 ≤ euclidRemoteness (c' * a + b, a)
        rw [hval c' hc'] at hqe ⊢
        split_ifs at hqe ⊢ with h0 h1
        · exact absurd hqe he
        · omega
        · exact absurd ((Nat.even_add.1 hqe).2 even_two) he

-- Numerator–denominator pair of a continued fraction, built from the right; the empty list
-- gives `(1, 0)`.
private def cfPair : List ℕ → ℕ × ℕ
  | [] => (1, 0)
  | a :: l => (a * (cfPair l).1 + (cfPair l).2, (cfPair l).1)

private theorem cfPair_cons (a : ℕ) (l : List ℕ) :
    cfPair (a :: l) = (a * (cfPair l).1 + (cfPair l).2, (cfPair l).1) := rfl

private theorem cfPair_coprime : ∀ l : List ℕ, Nat.Coprime (cfPair l).1 (cfPair l).2
  | [] => Nat.coprime_one_left 0
  | a :: l => by
    simp only [cfPair_cons]
    rw [Nat.coprime_mul_right_add_left, Nat.coprime_comm]
    exact cfPair_coprime l

private theorem cfPair_fst_pos : ∀ l : List ℕ, (∀ x ∈ l, 0 < x) → 0 < (cfPair l).1
  | [], _ => Nat.one_pos
  | a :: l, h => by
    have ih := cfPair_fst_pos l fun x hx => h x (by simp [hx])
    have hle : (cfPair l).1 ≤ a * (cfPair l).1 := Nat.le_mul_of_pos_left _ (h a (by simp))
    simp only [cfPair_cons]
    omega

-- For a nonempty list of positive partial quotients, the second entry of the pair is positive
-- and at most the first.
private theorem cfPair_cons_snd {a : ℕ} {l : List ℕ} (h : ∀ x ∈ a :: l, 0 < x) :
    0 < (cfPair (a :: l)).2 ∧ (cfPair (a :: l)).2 ≤ (cfPair (a :: l)).1 := by
  have hp := cfPair_fst_pos l fun x hx => h x (by simp [hx])
  have hle : (cfPair l).1 ≤ a * (cfPair l).1 := Nat.le_mul_of_pos_left _ (h a (by simp))
  simp only [cfPair_cons]
  omega

-- A continued fraction whose partial quotients after the first are positive is the quotient of
-- the entries of its pair.
private theorem cf_eq_div : ∀ l : List ℕ, (∀ x ∈ l.tail, 0 < x) →
    l.foldr (fun a x => (a : ℚ) + x⁻¹) 0 = ((cfPair l).1 : ℚ) / (cfPair l).2
  | [], _ => by simp [cfPair]
  | a :: l, h => by
    have hp : ((cfPair l).1 : ℚ) ≠ 0 := by exact_mod_cast (cfPair_fst_pos l h).ne'
    have hcons : (a :: l).foldr (fun a x => (a : ℚ) + x⁻¹) 0 =
        (a : ℚ) + (l.foldr (fun a x => (a : ℚ) + x⁻¹) 0)⁻¹ := rfl
    rw [hcons, cf_eq_div l fun x hx => h x (List.mem_of_mem_tail hx), inv_div]
    simp only [cfPair_cons, Nat.cast_add, Nat.cast_mul]
    rw [add_div, mul_div_cancel_right₀ _ hp]

-- The position of a nonempty continued fraction whose partial quotients after the first are
-- positive is its pair.
private theorem pos_cf {l : List ℕ} (hl : l ≠ []) (h : ∀ x ∈ l.tail, 0 < x) :
    ((l.foldr (fun a x => (a : ℚ) + x⁻¹) 0).num.toNat,
      (l.foldr (fun a x => (a : ℚ) + x⁻¹) 0).den) = cfPair l := by
  obtain ⟨a, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  have hq : (0 : ℤ) < ((cfPair (a :: l')).2 : ℤ) := by exact_mod_cast cfPair_fst_pos l' h
  have hcop : Nat.Coprime ((cfPair (a :: l')).1 : ℤ).natAbs ((cfPair (a :: l')).2 : ℤ).natAbs := by
    simpa only [Int.natAbs_natCast] using cfPair_coprime (a :: l')
  have hdiv : (a :: l').foldr (fun a x => (a : ℚ) + x⁻¹) 0 =
      (((cfPair (a :: l')).1 : ℤ) : ℚ) / (((cfPair (a :: l')).2 : ℤ) : ℚ) := by
    rw [cf_eq_div _ h, Int.cast_natCast, Int.cast_natCast]
  have hden := Rat.den_div_eq_of_coprime hq hcop
  rw [hdiv, Rat.num_div_eq_of_coprime hq hcop]
  refine Prod.ext ?_ ?_
  · simp
  · exact_mod_cast hden

-- Taking the daughter `c` times adds `c` copies of the second entry to the first.
private theorem add_mul_mem_calkinWilfRow {k x y : ℕ} (h : (x, y) ∈ calkinWilfRow k) (c : ℕ) :
    (x + c * y, y) ∈ calkinWilfRow (k + c) := by
  induction c with
  | zero => simpa using h
  | succ c ih =>
    have h' : (x + c * y + y, y) ∈ calkinWilfRow (k + c + 1) :=
      List.mem_flatMap.mpr ⟨_, ih, by simp⟩
    rw [Nat.add_one_mul, ← Nat.add_assoc x (c * y) y]
    exact h'

-- A nonempty continued fraction of positive partial quotients lies in the row given by the sum
-- of its partial quotients minus one.
private theorem cfPair_mem_calkinWilfRow : ∀ l : List ℕ, l ≠ [] → (∀ x ∈ l, 0 < x) →
    cfPair l ∈ calkinWilfRow (l.sum - 1)
  | [], hl, _ => absurd rfl hl
  | [a], _, h => by
    have ha := h a (by simp)
    have h₁ := add_mul_mem_calkinWilfRow (k := 0) (x := 1) (y := 1) (by simp [calkinWilfRow])
      (a - 1)
    have e : cfPair [a] = (1 + (a - 1) * 1, 1) := by
      simp only [cfPair, Prod.mk.injEq, and_true]
      omega
    rw [e, List.sum_singleton]
    simpa using h₁
  | a :: b :: l, _, h => by
    have ih := cfPair_mem_calkinWilfRow (b :: l) (List.cons_ne_nil b l)
      fun x hx => h x (by simp [hx])
    have hb := h b (by simp)
    have hrow := add_mul_mem_calkinWilfRow (swap_mem_calkinWilfRow ih) a
    have hsum : (a :: b :: l).sum - 1 = (b :: l).sum - 1 + a := by
      simp only [List.sum_cons]
      omega
    have e : cfPair (a :: b :: l) =
        ((cfPair (b :: l)).2 + a * (cfPair (b :: l)).1, (cfPair (b :: l)).1) := by
      rw [cfPair_cons, Nat.add_comm (a * (cfPair (b :: l)).1)]
    rw [hsum, e]
    exact hrow

/-- **Row of a continued fraction in the Calkin–Wilf tree.** Let $a_0, \dots, a_r$ be natural
numbers, with $r \ge 0$, such that $a_1, \dots, a_r$ are positive and $a_0 + \dots + a_r \ge 1$,
and let $u/v$, in lowest terms, be the value of the continued fraction
$a_0 + 1/(a_1 + 1/(\cdots + 1/a_r))$. Then the pair $(u, v)$ lies in row
$a_0 + \dots + a_r - 1$ of the Calkin–Wilf tree.

Source: Michael A. Jones and Brittany C. Ohlinger, *Self-Similar Structure of P-Positions
of the Game Euclid*, The Fibonacci Quarterly 62.1 (2024), Section 6, p. 26, recalling from
S. Hofmann, G. Schuster, and J. Steuding, *Euclid, Calkin & Wilf—playing with rationals*,
Elem. Math. 63.3 (2008), 109–117, the path from $1/1$ to a reduced fraction with a given
continued fraction expansion, whose length is $a_0 + \dots + a_r - 1$. -/
public theorem continued_fraction_mem_calkinWilfRow {l : List ℕ} (h : ∀ x ∈ l.tail, 0 < x)
    (hsum : 0 < l.sum) :
    ((l.foldr (fun a x => (a : ℚ) + x⁻¹) 0).num.toNat,
      (l.foldr (fun a x => (a : ℚ) + x⁻¹) 0).den) ∈ calkinWilfRow (l.sum - 1) := by
  have hl : l ≠ [] := by
    rintro rfl
    simp at hsum
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hl
  rw [pos_cf hl h]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · -- A leading `0` swaps the pair of the rest, which keeps the row.
    have ht : t ≠ [] := by
      rintro rfl
      simp at hsum
    have e : cfPair (0 :: t) = (cfPair t).swap := by
      rw [cfPair_cons, Nat.zero_mul, Nat.zero_add]
      rfl
    rw [e, List.sum_cons, Nat.zero_add]
    exact swap_mem_calkinWilfRow (cfPair_mem_calkinWilfRow t ht h)
  · refine cfPair_mem_calkinWilfRow (a :: t) (List.cons_ne_nil a t) fun x hx => ?_
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact h x hx

private theorem remoteness_one_one : euclidRemoteness (1, 1) = 0 :=
  smithRemoteness_of_moves_eq_empty euclidGame (1, 1) (show euclidMoves (1, 1) = ∅ by
    simp [euclidMoves])

private theorem remoteness_cfPair_two : euclidRemoteness (cfPair [2]) = 1 := by
  have h := euclidRemoteness_mul_add (a := 1) (b := 1) (c := 1) Nat.one_pos le_rfl le_rfl
  rw [remoteness_one_one, ite_eq_left (Or.inl rfl)] at h
  exact h

private theorem remoteness_cfPair_three : euclidRemoteness (cfPair [3]) = 1 := by
  have h := euclidRemoteness_mul_add (a := 1) (b := 1) (c := 2) Nat.one_pos le_rfl (by decide)
  rw [remoteness_one_one, ite_eq_left (Or.inr ⟨0, rfl⟩)] at h
  exact h

-- The remoteness after prepending a positive partial quotient to a nonempty continued fraction
-- of positive partial quotients.
private theorem remoteness_cfPair_cons {a : ℕ} {l : List ℕ} (hl : l ≠ [])
    (h : ∀ x ∈ a :: l, 0 < x) :
    euclidRemoteness (cfPair (a :: l)) =
      if a = 1 ∨ Even (euclidRemoteness (cfPair l)) then euclidRemoteness (cfPair l) + 1
      else euclidRemoteness (cfPair l) + 2 := by
  obtain ⟨b, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  obtain ⟨hq, hqp⟩ := cfPair_cons_snd (a := b) (l := l') fun x hx => h x (by simp [hx])
  exact euclidRemoteness_mul_add (c := a) hq hqp (h a (by simp))

private theorem pos_of_mem_replicate_append {m : ℕ} {l : List ℕ} (h : ∀ x ∈ l, 0 < x) :
    ∀ x ∈ List.replicate m 1 ++ l, 0 < x := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · rw [(List.mem_replicate.mp hx).2]
    exact Nat.one_pos
  · exact h x hx

-- Before a nonempty continued fraction of positive partial quotients, each leading partial
-- quotient `1` adds one to the remoteness.
private theorem remoteness_cfPair_replicate_append (m : ℕ) {l : List ℕ} (hl : l ≠ [])
    (h : ∀ x ∈ l, 0 < x) :
    euclidRemoteness (cfPair (List.replicate m 1 ++ l)) = euclidRemoteness (cfPair l) + m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hne : List.replicate m 1 ++ l ≠ [] := by simp [hl]
    have hcons := remoteness_cfPair_cons (a := 1) hne (pos_of_mem_replicate_append (m := m + 1) h)
    rw [ite_eq_left (Or.inl rfl), ih] at hcons
    rw [List.replicate_succ, List.cons_append, hcons, Nat.add_assoc]

/-- **Continued fractions with maximal optimal play in Euclid.** For natural numbers
$a_0, \dots, a_r$ write $[a_0, \dots, a_r]$ for the continued fraction
$a_0 + 1/(a_1 + 1/(\cdots + 1/a_r))$, and $1^j$ for a block of $j$ ones; read a positive rational
$u/v$ in lowest terms as the position $(u, v)$ of the Euclid game. Let $n \ge 1$, $i$ and $k$ be
natural numbers. If the position of $[1^{n-1}, 2]$ lies in row $k$ of the Calkin–Wilf tree, its
Smith remoteness is $k$. If the position of $[1^{n-1}, 3]$ lies in row $k$, its Smith remoteness
is less than $k$. If $1 \le i \le n - 2$ and the position of $[1^i, 2, 1^{n-2-i}, 2]$ lies in
row $k$, its Smith remoteness is $k$ when $i \equiv n \pmod 2$ and less than $k$ when
$i \not\equiv n \pmod 2$.

Proposition 6.6 also identifies these pairs as the ones taking the most steps in the Euclidean
algorithm, a result of Hopkins and Tangboonduangjit; that half is not part of this statement.

Source: Michael A. Jones and Brittany C. Ohlinger, *Self-Similar Structure of P-Positions
of the Game Euclid*, The Fibonacci Quarterly 62.1 (2024), Proposition 6.6. -/
public theorem continued_fraction_max_remoteness (n i k : ℕ) (hn : 1 ≤ n) :
    let cf : List ℕ → ℚ := fun l => l.foldr (fun a x => (a : ℚ) + x⁻¹) 0
    let pos : ℚ → euclidGame.Pos := fun q => (q.num.toNat, q.den)
    let rem := SpragueGrundy.smithRemoteness euclidGame
    let A := cf (List.replicate (n - 1) 1 ++ [2])
    let B := cf (List.replicate (n - 1) 1 ++ [3])
    let C := cf (List.replicate i 1 ++ [2] ++ List.replicate (n - 2 - i) 1 ++ [2])
    (((pos A).1, (pos A).2) ∈ calkinWilfRow k → rem (pos A) = k) ∧
      (((pos B).1, (pos B).2) ∈ calkinWilfRow k → rem (pos B) < k) ∧
      (1 ≤ i → i ≤ n - 2 → ((pos C).1, (pos C).2) ∈ calkinWilfRow k →
        (i % 2 = n % 2 → rem (pos C) = k) ∧ (i % 2 ≠ n % 2 → rem (pos C) < k)) := by
  intro cf pos rem A B C
  -- For a nonempty list of positive partial quotients, the row is the sum of the partial
  -- quotients minus one, and the remoteness is read off from the right.
  have hrow {l : List ℕ} (hl : l ≠ []) (h : ∀ x ∈ l, 0 < x) {k : ℕ}
      (hk : ((pos (cf l)).1, (pos (cf l)).2) ∈ calkinWilfRow k) : k = l.sum - 1 := by
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hl
    have hsum : 0 < (a :: t).sum := by
      have ha := h a (by simp)
      rw [List.sum_cons]
      omega
    exact eq_of_mem_calkinWilfRow hk
      (continued_fraction_mem_calkinWilfRow (fun x hx => h x (List.mem_of_mem_tail hx)) hsum)
  have hrem {l : List ℕ} (hl : l ≠ []) (h : ∀ x ∈ l, 0 < x) :
      rem (pos (cf l)) = euclidRemoteness (cfPair l) := by
    change euclidRemoteness ((l.foldr (fun a x => (a : ℚ) + x⁻¹) 0).num.toNat,
      (l.foldr (fun a x => (a : ℚ) + x⁻¹) 0).den) = _
    rw [pos_cf hl fun x hx => h x (List.mem_of_mem_tail hx)]
  have hA : ∀ x ∈ List.replicate (n - 1) 1 ++ [2], 0 < x := pos_of_mem_replicate_append (by simp)
  have hB : ∀ x ∈ List.replicate (n - 1) 1 ++ [3], 0 < x := pos_of_mem_replicate_append (by simp)
  refine ⟨fun hk => ?_, fun hk => ?_, fun hi₁ hi₂ hk => ?_⟩
  · have hk' := hrow (by simp) hA hk
    have hr : rem (pos A) = euclidRemoteness (cfPair (List.replicate (n - 1) 1 ++ [2])) :=
      hrem (by simp) hA
    rw [hr, remoteness_cfPair_replicate_append _ (by simp) (by simp), remoteness_cfPair_two]
    simp only [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one, List.sum_singleton]
      at hk'
    omega
  · have hk' := hrow (by simp) hB hk
    have hr : rem (pos B) = euclidRemoteness (cfPair (List.replicate (n - 1) 1 ++ [3])) :=
      hrem (by simp) hB
    rw [hr, remoteness_cfPair_replicate_append _ (by simp) (by simp), remoteness_cfPair_three]
    simp only [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one, List.sum_singleton]
      at hk'
    omega
  · have hC : ∀ x ∈ List.replicate i 1 ++ [2] ++ List.replicate (n - 2 - i) 1 ++ [2], 0 < x := by
      intro x hx
      simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hx
      omega
    have hk' := hrow (by simp) hC hk
    simp only [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one, List.sum_singleton]
      at hk'
    have hT : ∀ x ∈ 2 :: (List.replicate (n - 2 - i) 1 ++ [2]), 0 < x := by
      intro x hx
      simp only [List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil,
        or_false] at hx
      omega
    have hr : rem (pos C) =
        euclidRemoteness (cfPair (List.replicate i 1 ++ (2 :: (List.replicate (n - 2 - i) 1 ++
          [2])))) := by
      rw [show List.replicate i 1 ++ (2 :: (List.replicate (n - 2 - i) 1 ++ [2])) =
        List.replicate i 1 ++ [2] ++ List.replicate (n - 2 - i) 1 ++ [2] by simp]
      exact hrem (by simp) hC
    rw [hr, remoteness_cfPair_replicate_append _ (List.cons_ne_nil _ _) hT,
      remoteness_cfPair_cons (by simp) hT,
      remoteness_cfPair_replicate_append _ (by simp) (by simp), remoteness_cfPair_two]
    simp only [Nat.even_iff]
    constructor
    · intro hpar
      split_ifs with hE <;> omega
    · intro hpar
      split_ifs with hE <;> omega

end MetaMathlibExt
