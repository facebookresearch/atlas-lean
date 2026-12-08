/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Laurent
public import MathlibExt.Combinatorics.Enumerative.CatalanGrowthAreaGenFun
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Generating function for the capacity of Catalan words ending in their largest letter

For natural numbers $n$ and $i$, let $b(n, i; q)$ be the capacity distribution of the Catalan
words of length $n$ that end in $i$ and have all letters at most $i$, viewed in
$\mathbb{Z}[q, q^{-1}]$. This file proves that, for every $i \ge 1$, the generating function
$\sum_{n \ge 0} b(n, i; q)\, x^n$ equals $x^i$ times a product of $i$ inverted linear factors
involving the dilated and inverted area denominators $d_{j-1}(q^j x; 1/q)$.

The proof first establishes the $b(n, i)$ recurrence by splitting words at the rightmost
letter $i$ (adapting the argument for the $a(n, i)$ recurrence), then converts it into the
generating function identity $B_i = x B_{i-1} F_i$ and telescopes the product.

## References

* Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According to
  Capacity*, INTEGERS 25 (2025), Article A5, Lemma 4.
  <https://math.colgate.edu/~integers/z5/z5.pdf>
-/

namespace MetaMathlibExt

@[expose] public section

open Polynomial LaurentPolynomial

/-- **Dilating and inverting a power series.** For a natural number $j$ and a power series
$f(x; q) = \sum_{n \ge 0} f_n(q) x^n$ in $x$ over $\mathbb{Z}[q]$, the power series
$f(q^j x; 1/q)$ in $x$ over the Laurent polynomial ring $\mathbb{Z}[q, q^{-1}]$ is
$\sum_{n \ge 0} q^{jn} f_n(q^{-1}) x^n$.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Lemma 4. -/
public noncomputable def dilateInvertSeries (j : ℕ) (f : PowerSeries ℤ[X]) :
    PowerSeries (LaurentPolynomial ℤ) :=
  PowerSeries.mk fun n => T ((j * n : ℕ) : ℤ) * invert (toLaurent (PowerSeries.coeff n f))

namespace catalanMaxEndCapacityDist_genFun

open Finset

-- Capacity of words formed by appending blocks. These depth and capacity lemmas are the
-- ones used for the `catalanCapacityDist_recurrence` proof, which the recurrence below
-- adapts to words bounded by their last letter.

private abbrev beforeHeight {n : ℕ} (w : Fin n → ℕ) (k : Fin n) : ℕ :=
  (univ.filter (· < k)).sup w

private abbrev afterHeight {n : ℕ} (w : Fin n → ℕ) (k : Fin n) : ℕ :=
  (univ.filter (k < ·)).sup w

private abbrev depth {n : ℕ} (w : Fin n → ℕ) (k : Fin n) : ℕ :=
  min (beforeHeight w k) (afterHeight w k) - w k

private theorem depth_last {n : ℕ} (w : Fin (n + 1) → ℕ) : depth w (Fin.last n) = 0 := by
  have h : afterHeight w (Fin.last n) = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact Finset.sup_le fun k hk => ((not_lt_of_ge (Fin.le_last k)) (mem_filter.mp hk).2).elim
  simp [depth, h]

/-- For `v : Fin p → ℕ`, `u : Fin m → ℕ`, and a decidable predicate `P` on `Fin (p + m)`, the
filtered supremum of `Fin.append v u` is the join of the supremum of `v` over indices `a` with
`P (a.castAdd m)` and the supremum of `u` over indices `b` with `P (b.natAdd p)`. -/
private theorem sup_filter_append {p m : ℕ} (P : Fin (p + m) → Prop) [DecidablePred P]
    (v : Fin p → ℕ) (u : Fin m → ℕ) :
    (univ.filter P).sup (Fin.append v u) =
      (univ.filter fun a => P (a.castAdd m)).sup v ⊔
        (univ.filter fun b => P (b.natAdd p)).sup u := by
  apply eq_of_forall_ge_iff
  intro l
  simp only [Finset.sup_le_iff, mem_filter, mem_univ, true_and, sup_le_iff,
    Fin.forall_fin_add (m := p) (n := m), Fin.append_left, Fin.append_right]

/-- In `Fin (p + m)`, each position of the left block precedes each one of the right block. -/
private theorem castAdd_lt_natAdd {p m : ℕ} (a : Fin p) (b : Fin m) :
    a.castAdd m < b.natAdd p := by
  exact Fin.lt_def.mpr (Nat.lt_of_lt_of_le (Fin.castAdd_lt m a) (Fin.le_coe_natAdd p b))

-- The prefix depths are unchanged if the last prefix letter bounds either block from above.
private theorem depth_append_left {p m : ℕ} (v : Fin (p + 1) → ℕ) (u : Fin m → ℕ)
    (h : (∀ a, v a ≤ v (Fin.last p)) ∨ (∀ b, u b ≤ v (Fin.last p))) (a : Fin (p + 1)) :
    depth (Fin.append v u) (a.castAdd m) = depth v a := by
  let w := Fin.append v u
  have hl : beforeHeight w (a.castAdd m) = beforeHeight v a := by
    simp [w, sup_filter_append, (castAdd_lt_natAdd _ _).asymm]
    rfl
  have he : afterHeight w (a.castAdd m) = afterHeight v a ⊔ univ.sup u := by
    simp [w, sup_filter_append, castAdd_lt_natAdd]
    rfl
  change min (beforeHeight w (a.castAdd m)) (afterHeight w (a.castAdd m)) - w (a.castAdd m) = _
  have hw : w (a.castAdd m) = v a := Fin.append_left ..
  rw [hl, hw, he]
  rcases (Fin.le_last a).lt_or_eq with ha | rfl
  · have hlast : v (Fin.last p) ≤ afterHeight v a :=
      Finset.le_sup (mem_filter.mpr ⟨mem_univ _, ha⟩)
    change _ = min (beforeHeight v a) (afterHeight v a) - v a
    rcases h with hv | hu
    · have hv' : beforeHeight v a ≤ v (Fin.last p) := Finset.sup_le fun b _ => hv b
      rw [min_eq_left (hv'.trans (hlast.trans le_sup_left)), min_eq_left (hv'.trans hlast)]
    · rw [sup_eq_left.mpr (Finset.sup_le fun b _ => (hu b).trans hlast)]
  · rw [depth_last]
    apply Nat.sub_eq_zero_of_le
    rcases h with hv | hu
    · exact (min_le_left _ _).trans (Finset.sup_le fun b _ => hv b)
    · have h0 : afterHeight v (Fin.last p) = 0 := by simp [Fin.lt_iff_le_and_ne]
      exact (min_le_right _ _).trans (sup_le (by omega) (Finset.sup_le fun b _ => hu b))

private theorem capacity_snoc {p : ℕ} (v : Fin (p + 1) → ℕ) (i : ℕ)
    (h : (∀ a, v a ≤ v (Fin.last p)) ∨ i ≤ v (Fin.last p)) :
    wordCapacity (Fin.snoc (α := fun _ => ℕ) v i) = wordCapacity v := by
  let u : Fin 1 → ℕ := fun _ => i
  have e : Fin.append v u = Fin.snoc (α := fun _ => ℕ) v i := Fin.append_right_eq_snoc ..
  rw [← e]
  change (∑ a, depth (Fin.append v u) a) = ∑ a, depth v a
  rw [Fin.sum_univ_castSucc, depth_last, add_zero]
  exact sum_congr rfl fun a _ => depth_append_left v u (h.imp id fun hi _ => hi) a

-- Between a tall prefix endpoint and the terminal `i`, the water level is exactly `i`.
private theorem capacity_append_snoc {p m : ℕ} (v : Fin (p + 1) → ℕ) (u : Fin m → ℕ)
    {i : ℕ} (hv : i ≤ v (Fin.last p)) (hu : ∀ b, u b ≤ i) :
    wordCapacity (Fin.snoc (α := fun _ => ℕ) (Fin.append v u) i) =
      wordCapacity v + (m * i - wordArea u) := by
  rw [← Fin.append_snoc]
  let t := Fin.snoc (α := fun _ => ℕ) u i
  let w := Fin.append v t
  have ht (b : Fin (m + 1)) : t b ≤ i := by
    refine Fin.lastCases ?_ ?_ b
    · simp [t]
    · intro b
      simpa [t] using hu b
  have htail (b : Fin m) : depth w (b.castSucc.natAdd (p + 1)) = i - u b := by
    let k := b.castSucc.natAdd (p + 1)
    have hL : i ≤ beforeHeight w k := hv.trans (by
      simpa only [w, Fin.append_left] using (Finset.le_sup (f := w)
        (mem_filter.mpr ⟨mem_univ ((Fin.last p).castAdd (m + 1)),
          castAdd_lt_natAdd (Fin.last p) b.castSucc⟩)))
    have hR : afterHeight w k = i := by
      have e : afterHeight w k = afterHeight t b.castSucc := by
        simp [w, k, sup_filter_append, (castAdd_lt_natAdd _ _).asymm]
      rw [e]
      refine le_antisymm (Finset.sup_le fun b' _ => ht b') ?_
      simpa [t] using
        (Finset.le_sup (f := t) (mem_filter.mpr ⟨mem_univ _, Fin.castSucc_lt_last b⟩))
    change min (beforeHeight w k) (afterHeight w k) - w k = _
    simp only [hR, min_eq_right hL, w, k, Fin.append_right, t, Fin.snoc_castSucc]
  change (∑ a, depth w a) = (∑ a, depth v a) + (m * i - ∑ b, u b)
  rw [Fin.sum_univ_add (a := p + 1) (b := m + 1)]
  rw [Fin.sum_univ_castSucc (f := fun b => depth w (b.natAdd (p + 1))), Fin.natAdd_last]
  have hlast : depth w (Fin.last (p + 1 + m)) = 0 := depth_last w
  rw [hlast, add_zero]
  congr 1
  · exact sum_congr rfl fun a _ => depth_append_left v t (Or.inr fun b => (ht b).trans hv) a
  · calc
      _ = ∑ b : Fin m, (i - u b) := sum_congr rfl fun b _ => htail b
      _ = _ := by rw [sum_tsub_distrib univ (f := fun _ : Fin m => i) (fun b _ => hu b)]; simp

private theorem ending_succ {n i : ℕ} (S : Finset (Fin (n + 1) → ℕ)) :
    wordsEndingIn S i = S.filter fun w => w (Fin.last n) = i := by
  ext w
  rw [mem_wordsEndingIn_iff, mem_filter]
  exact and_congr_right fun _ => ⟨fun ⟨_, h⟩ => h, fun h => ⟨Nat.succ_pos n, h⟩⟩

private theorem growth_mem {m i : ℕ} (u : Fin (m + 1) → ℕ) :
    u ∈ catalanGrowthWords (m + 1) i ↔
      (∀ b, 1 ≤ u b ∧ u b ≤ i) ∧
      (∀ a b : Fin (m + 1), b.val = a.val + 1 → u b ≤ u a + 1) ∧ u (Fin.last m) = i := by
  rw [catalanGrowthWords, ending_succ]
  simp only [mem_filter, Fintype.mem_piFinset, mem_Icc, and_assoc]

-- Adjacent positions are in the same block, except at the single join.
private theorem append_mem {p m : ℕ} (v : Fin (p + 1) → ℕ) (u : Fin (m + 1) → ℕ) :
    Fin.append v u ∈ catalanWords (p + 1 + (m + 1)) ↔
      v ∈ catalanWords (p + 1) ∧ (∀ b, 1 ≤ u b) ∧
      (∀ a b : Fin (m + 1), b.val = a.val + 1 → u b ≤ u a + 1) ∧
      u 0 ≤ v (Fin.last p) + 1 := by
  rw [mem_catalanWords_iff, mem_catalanWords_iff]
  constructor
  · rintro ⟨hpos, hzero, hstep⟩
    refine ⟨⟨fun a => ?_, fun a ha => ?_, fun a b hab => ?_⟩, fun b => ?_,
      fun a b hab => ?_, ?_⟩
    · simpa using hpos (a.castAdd (m + 1))
    · simpa using hzero (a.castAdd (m + 1)) ha
    · simpa using hstep (a.castAdd (m + 1)) (b.castAdd (m + 1)) hab
    · simpa using hpos (b.natAdd (p + 1))
    · simpa using hstep (a.natAdd (p + 1)) (b.natAdd (p + 1)) (by simp [hab, Nat.add_assoc])
    · simpa using hstep ((Fin.last p).castAdd (m + 1)) ((0 : Fin (m + 1)).natAdd (p + 1)) rfl
  · rintro ⟨⟨hp, hz, hs⟩, ht, hs', hc⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [Fin.forall_fin_add (m := p + 1) (n := m + 1)]
      simpa only [Fin.append_left, Fin.append_right] using And.intro hp ht
    · rw [Fin.forall_fin_add (m := p + 1) (n := m + 1)]
      simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.append_left, Fin.append_right]
      exact ⟨hz, fun _ h => by omega⟩
    · rw [Fin.forall_fin_add (m := p + 1) (n := m + 1)]
      constructor <;> intro a <;> rw [Fin.forall_fin_add (m := p + 1) (n := m + 1)] <;>
        simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.append_left, Fin.append_right]
      · refine ⟨hs a, ?_⟩
        intro b hab
        have ea : a = Fin.last p := Fin.ext (by have := a.isLt; simp; omega)
        have eb : b = 0 := Fin.ext (by rw [Fin.val_zero]; have := a.isLt; omega)
        rwa [ea, eb]
      · refine ⟨fun b hab => ?_, fun b hab => hs' a b (by omega)⟩
        have := b.isLt
        omega

private theorem height_le_index {n : ℕ} {w : Fin n → ℕ} (hw : w ∈ catalanWords n) (k : Fin n) :
    w k ≤ k.val + 1 := by
  obtain ⟨_, hzero, hstep⟩ := (mem_catalanWords_iff w).mp hw
  induction h : k.val generalizing k with
  | zero => rw [hzero k h]
  | succ j ih =>
    let a : Fin n := ⟨j, by have := k.isLt; omega⟩
    exact (hstep a k h).trans (Nat.succ_le_succ (ih a rfl))

private def IsGap {n : ℕ} (i m : ℕ) (w : Fin (n + 1) → ℕ) : Prop :=
  ∃ k : Fin (n + 1), k.val + m = n ∧ i ≤ w k ∧ ∀ a, k < a → w a < i

-- The rightmost tall position singles out a unique gap length, including the empty gap.
private theorem gap_unique {n i m m' : ℕ} {w : Fin (n + 1) → ℕ}
    (hm : IsGap i m w) (hm' : IsGap i m' w) : m = m' := by
  obtain ⟨k, hk, ht, hlow⟩ := hm
  obtain ⟨k', hk', ht', hlow'⟩ := hm'
  rcases lt_trichotomy k k' with h | rfl | h
  · exact ((hlow k' h).not_ge ht').elim
  · omega
  · exact ((hlow' k h).not_ge ht).elim

private theorem area_le_mul {m i : ℕ} (u : Fin m → ℕ) (hu : ∀ b, u b ≤ i) :
    wordArea u ≤ m * i := by
  calc
    wordArea u ≤ ∑ _ : Fin m, i := sum_le_sum fun b _ => hu b
    _ = _ := by simp

private def precedingWords (n i : ℕ) : Finset (Fin (n + 1) → ℕ) :=
  (catalanWords (n + 1)).filter fun w => i ≤ w (Fin.last n) + 1

private theorem mem_snoc_ending {n i : ℕ} (hi : 1 ≤ i) (v : Fin (n + 1) → ℕ) :
    Fin.snoc (α := fun _ => ℕ) v i ∈ wordsEndingIn (catalanWords (n + 2)) i ↔
      v ∈ precedingWords n i := by
  let u : Fin 1 → ℕ := fun _ => i
  have e : Fin.append v u = Fin.snoc (α := fun _ => ℕ) v i := Fin.append_right_eq_snoc ..
  rw [ending_succ, mem_filter, Fin.snoc_last, ← e, append_mem (m := 0)]
  simp [u, hi, precedingWords]

-- Prefixes of `b(n+2, i)` words: Catalan words bounded by `i` whose last letter can
-- be followed by `i`.
private def bPreceding (n i : ℕ) : Finset (Fin (n + 1) → ℕ) :=
  (precedingWords n i).filter fun w => ∀ k, w k ≤ i

private noncomputable def snocWeight {n : ℕ} (i : ℕ) (w : Fin (n + 1) → ℕ) :
    LaurentPolynomial ℤ :=
  T (wordCapacity (Fin.snoc (α := fun _ => ℕ) w i) : ℤ)

-- Appending `i` preserves the bound `i` on letters.
private theorem snoc_bounded_iff {n : ℕ} (v : Fin (n + 1) → ℕ) (i : ℕ) :
    (∀ j, Fin.snoc (α := fun _ => ℕ) v i j ≤ i) ↔ (∀ a, v a ≤ i) := by
  rw [Fin.forall_fin_succ']
  simp

private theorem mem_snoc_bEnd {n i : ℕ} (hi : 1 ≤ i) (v : Fin (n + 1) → ℕ) :
    Fin.snoc (α := fun _ => ℕ) v i ∈
        wordsBoundedBy (wordsEndingIn (catalanWords (n + 2)) i) i ↔
      v ∈ bPreceding n i := by
  rw [show wordsBoundedBy (wordsEndingIn (catalanWords (n + 2)) i) i =
      (wordsEndingIn (catalanWords (n + 2)) i).filter (fun w => ∀ k, w k ≤ i) from rfl,
    mem_filter, mem_snoc_ending hi, bPreceding, mem_filter, snoc_bounded_iff]

private theorem dist_eq_sum_snoc_b {n i : ℕ} (hi : 1 ≤ i) :
    toLaurent (catalanMaxEndCapacityDist (n + 2) i) =
      ∑ v ∈ bPreceding n i, snocWeight i v := by
  simp only [catalanMaxEndCapacityDist, capacityDist, map_sum, toLaurent_X_pow]
  symm
  refine Finset.sum_nbij' (Fin.snoc (α := fun _ => ℕ) · i) Fin.init ?_ ?_ ?_ ?_ ?_
  · exact fun w hw => (mem_snoc_bEnd hi w).mpr hw
  · intro w hw
    have hlast := (mem_wordsEndingIn_iff.mp (mem_filter.mp hw).1).2
    obtain ⟨_, hl⟩ := hlast
    apply (mem_snoc_bEnd hi _).mp
    have e : Fin.snoc (α := fun _ => ℕ) (Fin.init w) i = w := by
      have h : w (Fin.last (n + 1)) = i := hl
      rw [← h, Fin.snoc_init_self]
    rwa [e]
  · exact fun w _ => Fin.init_snoc ..
  · intro w hw
    obtain ⟨_, hl⟩ := (mem_wordsEndingIn_iff.mp (mem_filter.mp hw).1).2
    have h : w (Fin.last (n + 1)) = i := hl
    rw [← h, Fin.snoc_init_self]
  · exact fun _ _ => rfl

-- Membership in the set of words counted by `b`, with the last letter exposed.
private theorem mem_bEndWords {p i : ℕ} {w : Fin (p + 1) → ℕ} :
    w ∈ wordsBoundedBy (wordsEndingIn (catalanWords (p + 1)) i) i ↔
      w ∈ catalanWords (p + 1) ∧ w (Fin.last p) = i ∧ ∀ k, w k ≤ i := by
  unfold wordsBoundedBy
  rw [ending_succ, mem_filter, mem_filter]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

private noncomputable def gapWords (n i m : ℕ) : Finset (Fin (n + 1) → ℕ) := by
  classical
  exact (bPreceding n i).filter (IsGap i m)

private noncomputable def lowWords (n i : ℕ) : Finset (Fin (n + 1) → ℕ) :=
  (bPreceding n i).filter fun w => ∀ k, w k < i

-- The empty gap means ending in `i` while staying bounded by `i`.
private theorem gap_zero (n i : ℕ) :
    gapWords n i 0 = wordsBoundedBy (wordsEndingIn (catalanWords (n + 1)) i) i := by
  classical
  ext w
  simp only [gapWords, bPreceding, precedingWords, mem_filter, IsGap, Nat.add_zero]
  constructor
  · rintro ⟨⟨⟨hw, _⟩, hb⟩, k, hk, hki, _⟩
    have e : k = Fin.last n := Fin.ext hk
    rw [mem_bEndWords]
    exact ⟨hw, by have hkb := hb (Fin.last n); rw [← e] at hkb ⊢; omega, hb⟩
  · intro hw
    rw [mem_bEndWords] at hw
    obtain ⟨hw, hlast, hb⟩ := hw
    exact ⟨⟨⟨hw, by omega⟩, hb⟩, Fin.last n, rfl, by omega,
      fun a ha => ((Fin.le_last a).not_gt ha).elim⟩

private theorem sum_gap_zero (n i : ℕ) :
    (∑ w ∈ gapWords n i 0, snocWeight i w) =
      toLaurent (catalanMaxEndCapacityDist (n + 1) i) := by
  rw [gap_zero]
  have hsum : toLaurent (catalanMaxEndCapacityDist (n + 1) i) =
      ∑ w ∈ wordsBoundedBy (wordsEndingIn (catalanWords (n + 1)) i) i,
        (T (wordCapacity w : ℤ) : LaurentPolynomial ℤ) := by
    simp only [catalanMaxEndCapacityDist, capacityDist, map_sum, toLaurent_X_pow]
  rw [hsum]
  refine sum_congr rfl fun w hw => ?_
  have hlast : w (Fin.last n) = i := (mem_bEndWords.mp hw).2.1
  rw [snocWeight, capacity_snoc w i (Or.inr (by omega))]

private theorem lowWords_eq (n i : ℕ) :
    lowWords n i = wordsBoundedBy (wordsEndingIn (catalanWords (n + 1)) (i - 1)) (i - 1) := by
  ext w
  simp only [lowWords, bPreceding, precedingWords, mem_filter]
  constructor
  · rintro ⟨⟨⟨hw, _⟩, _⟩, ha⟩
    rw [mem_bEndWords]
    have hlast := ha (Fin.last n)
    exact ⟨hw, by omega, fun k => by have := ha k; omega⟩
  · intro hw
    rw [mem_bEndWords] at hw
    obtain ⟨hw, hl, ha⟩ := hw
    have hp := ((mem_catalanWords_iff w).mp hw).1 (Fin.last n)
    exact ⟨⟨⟨hw, by omega⟩, fun k => by have := ha k; omega⟩,
      fun k => by have := ha k; omega⟩

private theorem sum_low (n i : ℕ) :
    (∑ w ∈ lowWords n i, snocWeight i w) =
      toLaurent (catalanMaxEndCapacityDist (n + 1) (i - 1)) := by
  have hsum : toLaurent (catalanMaxEndCapacityDist (n + 1) (i - 1)) =
      ∑ w ∈ wordsBoundedBy (wordsEndingIn (catalanWords (n + 1)) (i - 1)) (i - 1),
        (T (wordCapacity w : ℤ) : LaurentPolynomial ℤ) := by
    simp only [catalanMaxEndCapacityDist, capacityDist, map_sum, toLaurent_X_pow]
  rw [lowWords_eq, hsum]
  refine sum_congr rfl fun w hw => ?_
  rw [mem_bEndWords] at hw
  obtain ⟨hw, hl, hbound⟩ := hw
  rw [snocWeight, capacity_snoc w i (Or.inl fun k => hl.symm ▸ hbound k)]

private theorem preceding_partition (n i : ℕ) :
    bPreceding n i = lowWords n i ∪ (Icc 0 (n + 1 - i)).biUnion (gapWords n i) := by
  classical
  ext w
  constructor
  · intro hw
    let s := (univ : Finset (Fin (n + 1))).filter fun k => i ≤ w k
    by_cases hs : s.Nonempty
    · let k := s.max' hs
      have ht : i ≤ w k := (mem_filter.mp (max'_mem s hs)).2
      have hmem : w ∈ catalanWords (n + 1) := (mem_filter.mp (mem_filter.mp hw).1).1
      have hkl : i ≤ k.val + 1 := ht.trans (height_le_index hmem k)
      refine mem_union_right _ (mem_biUnion.mpr ⟨n - k.val, mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩, ?_⟩)
      · have := k.isLt
        omega
      · refine mem_filter.mpr ⟨hw, k, ?_, ht, fun a ha => ?_⟩
        · have := k.isLt
          omega
        · exact lt_of_not_ge fun h => ha.not_ge (le_max' s a (mem_filter.mpr ⟨mem_univ _, h⟩))
    · exact mem_union_left _ (mem_filter.mpr ⟨hw, fun a => lt_of_not_ge fun ha =>
        hs ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩⟩)
  · intro hw
    rcases mem_union.mp hw with hl | ht
    · exact (mem_filter.mp hl).1
    · obtain ⟨m, _, hm⟩ := mem_biUnion.mp ht
      exact (mem_filter.mp hm).1

private theorem sum_partition (n i : ℕ) :
    (∑ w ∈ bPreceding n i, snocWeight i w) =
      (∑ w ∈ lowWords n i, snocWeight i w) +
        ∑ m ∈ Icc 0 (n + 1 - i), ∑ w ∈ gapWords n i m, snocWeight i w := by
  classical
  rw [preceding_partition, sum_union, sum_biUnion]
  · intro m _ m' _ hne
    exact disjoint_left.mpr fun w hm hm' =>
      hne (gap_unique (mem_filter.mp hm).2 (mem_filter.mp hm').2)
  · apply disjoint_left.mpr
    intro w hl ht
    obtain ⟨m, _, hm⟩ := mem_biUnion.mp ht
    obtain ⟨k, _, hk, _⟩ := (mem_filter.mp hm).2
    exact ((mem_filter.mp hl).2 k).not_ge hk

-- For a prescribed positive gap, splitting and concatenating are inverse operations.
private theorem append_mem_gap {p m i : ℕ} (v : Fin (p + 1) → ℕ) (u : Fin (m + 1) → ℕ) :
    Fin.append v u ∈ gapWords (p + 1 + m) i (m + 1) ↔
      v ∈ wordsBoundedBy (wordsEndingIn (catalanWords (p + 1)) i) i ∧
        u ∈ catalanGrowthWords (m + 1) (i - 1) := by
  let w : Fin (p + 1 + m + 1) → ℕ := Fin.append (m := p + 1) (n := m + 1) v u
  have ht : w (Fin.last (p + 1 + m)) = u (Fin.last m) := by
    rw [← Fin.natAdd_last]
    exact Fin.append_right ..
  have hgap : IsGap (n := p + 1 + m) i (m + 1) w ↔
      i ≤ v (Fin.last p) ∧ ∀ b, u b < i := by
    let k := (Fin.last p).castAdd (m + 1)
    have hk : k.val + (m + 1) = p + 1 + m := by
      change p + (m + 1) = p + 1 + m
      omega
    have hkt : ∀ a : Fin (p + 1), ¬ k < a.castAdd (m + 1) := fun a h =>
      (Fin.le_last a).not_gt (show Fin.last p < a from h)
    have hkr (b : Fin (m + 1)) : k < b.natAdd (p + 1) := by
      exact castAdd_lt_natAdd (Fin.last p) b
    constructor
    · rintro ⟨a, ha, hv, hu⟩
      have e : a = k := Fin.ext (by omega)
      subst a
      exact ⟨by simpa only [w, k, Fin.append_left] using hv,
        fun b => by simpa only [w, Fin.append_right] using hu _ (hkr b)⟩
    · rintro ⟨hv, hu⟩
      refine ⟨k, hk, by simpa only [w, k, Fin.append_left] using hv, ?_⟩
      change ∀ a : Fin (p + 1 + (m + 1)), k < a → w a < i
      rw [Fin.forall_fin_add (m := p + 1) (n := m + 1)]
      exact ⟨fun a ha => (hkt a ha).elim,
        fun b _ => by simpa only [w, Fin.append_right] using hu b⟩
  have hmem : w ∈ catalanWords (p + 1 + m + 1) ↔
      v ∈ catalanWords (p + 1) ∧ (∀ b, 1 ≤ u b) ∧
      (∀ a b : Fin (m + 1), b.val = a.val + 1 → u b ≤ u a + 1) ∧
      u 0 ≤ v (Fin.last p) + 1 := append_mem v u
  change w ∈ gapWords (p + 1 + m) i (m + 1) ↔ _
  simp only [gapWords, bPreceding, precedingWords, mem_filter, hgap, ht, hmem, growth_mem,
    mem_bEndWords]
  constructor
  · rintro ⟨⟨⟨⟨hv, hpos, hstep, _⟩, hlast⟩, hwbound⟩, hj, hlt⟩
    have hvlast : v (Fin.last p) = i := by
      have hb := hwbound ((Fin.last p).castAdd (m + 1))
      simp only [w, Fin.append_left] at hb
      omega
    refine ⟨⟨hv, hvlast, fun a => ?_⟩, (fun b => ⟨hpos b, ?_⟩), hstep, ?_⟩
    · have hb := hwbound (a.castAdd (m + 1))
      simpa only [w, Fin.append_left] using hb
    · have := hlt b
      omega
    · have := hlt (Fin.last m)
      omega
  · rintro ⟨⟨hvcat, hvlast, hvbound⟩, hupos, hstep, hulast⟩
    have hi : 1 < i := by
      have h1 := (hupos (Fin.last m)).1
      omega
    have hwbound : ∀ j, w j ≤ i := by
      have hsplit : ∀ j : Fin ((p + 1) + (m + 1)), w j ≤ i := by
        rw [Fin.forall_fin_add (m := p + 1) (n := m + 1)]
        constructor
        · intro a
          simp only [w, Fin.append_left]
          exact hvbound a
        · intro b
          simp only [w, Fin.append_right]
          have := (hupos b).2
          omega
      exact hsplit
    refine ⟨⟨⟨⟨hvcat, fun b => (hupos b).1, hstep, ?_⟩, ?_⟩, hwbound⟩, ?_, ?_⟩
    · have := (hupos 0).2
      omega
    · omega
    · omega
    · intro b
      have := (hupos b).2
      omega

private theorem sum_bEnd (p i : ℕ) :
    (∑ v ∈ wordsBoundedBy (wordsEndingIn (catalanWords (p + 1)) i) i,
      (T (wordCapacity v : ℤ) : LaurentPolynomial ℤ)) =
      toLaurent (catalanMaxEndCapacityDist (p + 1) i) := by
  simp only [catalanMaxEndCapacityDist, capacityDist, map_sum, toLaurent_X_pow]

private theorem sum_gap_pos (p m i : ℕ) :
    (∑ w ∈ gapWords (p + 1 + m) i (m + 1), snocWeight i w) =
      T (((m + 1) * i : ℕ) : ℤ) * toLaurent (catalanMaxEndCapacityDist (p + 1) i) *
        invert (toLaurent (areaDist (catalanGrowthWords (m + 1) (i - 1)))) := by
  let S := wordsBoundedBy (wordsEndingIn (catalanWords (p + 1)) i) i
  let U := catalanGrowthWords (m + 1) (i - 1)
  let L : LaurentPolynomial ℤ := T (((m + 1) * i : ℕ) : ℤ)
  have h := sum_bEnd p i
  change (∑ v ∈ S, (T (wordCapacity v : ℤ) : LaurentPolynomial ℤ)) = _ at h
  rw [← h]
  change (∑ w ∈ gapWords (p + 1 + m) i (m + 1), snocWeight i w) =
    L * (∑ v ∈ S, (T (wordCapacity v : ℤ) : LaurentPolynomial ℤ)) *
      invert (toLaurent (areaDist U))
  simp only [areaDist, map_sum, toLaurent_X_pow, invert_T, mul_sum, sum_mul]
  rw [sum_comm]
  rw [← Finset.sum_product (f := fun x : (Fin (p + 1) → ℕ) × (Fin (m + 1) → ℕ) =>
    L * T (wordCapacity x.1 : ℤ) * T (-(wordArea x.2 : ℤ)))]
  symm
  refine Finset.sum_nbij' (fun x => Fin.append (m := p + 1) (n := m + 1) x.1 x.2)
    (fun w => (fun a => w (a.castAdd (m + 1)), fun b => w (b.natAdd (p + 1))))
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact (append_mem_gap x.1 x.2).mpr (mem_product.mp hx)
  · intro w hw
    apply mem_product.mpr
    apply (append_mem_gap _ _).mp
    rwa [Fin.append_castAdd_natAdd]
  · rintro ⟨v, u⟩ _
    simp only [Fin.append_left, Fin.append_right]
  · intro w _
    exact Fin.append_castAdd_natAdd
  · rintro ⟨v, u⟩ hx
    have hm := mem_product.mp hx
    have hm1 : v ∈ S := hm.1
    have hv : i ≤ v (Fin.last p) := by
      have hlast := (mem_bEndWords.mp hm1).2.1
      omega
    have hu' : ∀ b, u b ≤ i := fun b => (((growth_mem u).mp hm.2).1 b).2.trans (Nat.sub_le ..)
    have ha := area_le_mul u hu'
    simp only [snocWeight, capacity_append_snoc v u hv hu', Nat.cast_add, Nat.cast_sub ha, L,
      ← T_add]
    congr 1
    abel

private theorem sum_gap (n i m : ℕ) (hi : 1 < i) (hm : m ∈ Icc 1 (n + 1 - i)) :
    (∑ w ∈ gapWords n i m, snocWeight i w) =
      T ((m * i : ℕ) : ℤ) * toLaurent (catalanMaxEndCapacityDist (n + 1 - m) i) *
        invert (toLaurent (areaDist (catalanGrowthWords m (i - 1)))) := by
  rw [mem_Icc] at hm
  have h : n + 1 - m + (m - 1) = n := by omega
  have h' : n + 1 - m = (n - m) + 1 := by omega
  have hs : (m - 1) + 1 = m := by omega
  have e := sum_gap_pos (n - m) (m - 1) i
  rwa [← h', hs, h] at e

-- Recurrence for `b(n, i)`, by splitting off the last letter and then at the
-- rightmost remaining `i`, as for the `a(n, i)` recurrence.
private theorem b_recurrence (n i : ℕ) (hi : 1 < i) (hin : i < n) :
    toLaurent (catalanMaxEndCapacityDist n i) =
      toLaurent (catalanMaxEndCapacityDist (n - 1) i) +
        toLaurent (catalanMaxEndCapacityDist (n - 1) (i - 1)) +
        ∑ m ∈ Finset.Icc 1 (n - i - 1),
          T ((m * i : ℕ) : ℤ) * toLaurent (catalanMaxEndCapacityDist (n - m - 1) i) *
            invert (toLaurent (areaDist (catalanGrowthWords m (i - 1)))) := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  rw [dist_eq_sum_snoc_b (by omega : 1 ≤ i), sum_partition, sum_low]
  have hIcc : Icc 0 (k + 1 - i) = insert 0 (Icc 1 (k + 1 - i)) := by
    ext m
    simp only [mem_Icc, mem_insert]
    omega
  rw [hIcc, sum_insert (by simp), sum_gap_zero]
  simp only [show k + 2 - 1 = k + 1 by omega,
    show k + 2 - i - 1 = k + 1 - i by omega,
    show ∀ m, k + 2 - m - 1 = k + 1 - m from fun m => by omega]
  have hS : (∑ m ∈ Icc 1 (k + 1 - i), ∑ w ∈ gapWords k i m, snocWeight i w) =
      ∑ m ∈ Finset.Icc 1 (k + 1 - i),
        T ((m * i : ℕ) : ℤ) * toLaurent (catalanMaxEndCapacityDist (k + 1 - m) i) *
          invert (toLaurent (areaDist (catalanGrowthWords m (i - 1)))) :=
    sum_congr rfl fun m hm => sum_gap k i m hi hm
  rw [hS]
  abel

-- No Catalan word of length `n` ends in `i > n`, so `b(n, i) = 0` then.
private theorem b_words_empty_of_lt {n i : ℕ} (h : n < i) :
    wordsBoundedBy (wordsEndingIn (catalanWords n) i) i = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro w hw
  simp only [wordsBoundedBy, wordsEndingIn, mem_filter] at hw
  obtain ⟨⟨hwmem, k, hk, hlast⟩, -⟩ := hw
  have hle := height_le_index hwmem k
  have hklt := k.isLt
  omega

private theorem b_eq_zero_of_lt {n i : ℕ} (h : n < i) :
    catalanMaxEndCapacityDist n i = 0 := by
  simp only [catalanMaxEndCapacityDist, capacityDist, b_words_empty_of_lt h, sum_empty]

private theorem b_one_eq_one {n : ℕ} (hn : 1 ≤ n) :
    catalanMaxEndCapacityDist n 1 = 1 :=
  (catalanCapacityDist_boundary n hn).2.2.1

private theorem b_diag_eq_one {n : ℕ} (hn : 1 ≤ n) :
    catalanMaxEndCapacityDist n n = 1 :=
  (catalanCapacityDist_boundary n hn).2.2.2

-- There is no empty word ending in `j`.
private theorem areaDist_growth_zero (j : ℕ) : areaDist (catalanGrowthWords 0 j) = 0 := by
  rw [areaDist_catalanGrowthWords_eq_sum, sum_eq_zero]
  intro i _
  exact catalanGrowthAreaDist_length_zero j i

-- The `b`-series, the twisted area series, and the product factors.
private noncomputable abbrev bSeries (i : ℕ) : PowerSeries (LaurentPolynomial ℤ) :=
  PowerSeries.mk fun n => toLaurent (catalanMaxEndCapacityDist n i)

private noncomputable abbrev cSeries (i : ℕ) : PowerSeries (LaurentPolynomial ℤ) :=
  PowerSeries.mk fun m => T ((i * m : ℕ) : ℤ) *
    invert (toLaurent (areaDist (catalanGrowthWords m (i - 1))))

private noncomputable abbrev factorInner (j : ℕ) : PowerSeries (LaurentPolynomial ℤ) :=
  PowerSeries.X *
    PowerSeries.invOfUnit (dilateInvertSeries j (catalanGrowthDen (j - 1))) 1 *
    ∑ m ∈ Finset.Icc 1 (j - 1),
      PowerSeries.C (T (((j * (j - m) + m.choose 2 : ℕ) : ℤ) - (j.choose 2 : ℕ))) *
        PowerSeries.X ^ (j - m) * dilateInvertSeries j (catalanGrowthDen (m - 1))

private noncomputable abbrev factor (j : ℕ) : PowerSeries (LaurentPolynomial ℤ) :=
  PowerSeries.invOfUnit (1 - PowerSeries.X - factorInner j) 1

-- Dilating and inverting is a ring homomorphism on power series.
private theorem dilateInvertSeries_zero (j : ℕ) : dilateInvertSeries j 0 = 0 := by
  apply PowerSeries.ext
  intro n
  simp [dilateInvertSeries]

private theorem dilateInvertSeries_one (j : ℕ) : dilateInvertSeries j 1 = 1 := by
  apply PowerSeries.ext
  intro n
  simp only [dilateInvertSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hn : n = 0 <;> simp [hn]

private theorem dilateInvertSeries_add (j : ℕ) (f g : PowerSeries ℤ[X]) :
    dilateInvertSeries j (f + g) = dilateInvertSeries j f + dilateInvertSeries j g := by
  apply PowerSeries.ext
  intro n
  simp only [dilateInvertSeries, PowerSeries.coeff_mk, map_add, mul_add]

private theorem dilateInvertSeries_mul (j : ℕ) (f g : PowerSeries ℤ[X]) :
    dilateInvertSeries j (f * g) = dilateInvertSeries j f * dilateInvertSeries j g := by
  apply PowerSeries.ext
  intro n
  simp only [dilateInvertSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_sum, map_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [mem_antidiagonal] at hp
  have hjn : j * n = j * p.1 + j * p.2 := by rw [← hp, Nat.mul_add]
  have hcast : ((j * n : ℕ) : ℤ) = ((j * p.1 : ℕ) : ℤ) + ((j * p.2 : ℕ) : ℤ) := by
    rw [hjn, Nat.cast_add]
  rw [hcast, T_add]
  ring

private theorem dilateInvertSeries_C (j : ℕ) (p : ℤ[X]) :
    dilateInvertSeries j (PowerSeries.C p) = PowerSeries.C (invert (toLaurent p)) := by
  apply PowerSeries.ext
  intro n
  simp only [dilateInvertSeries, PowerSeries.coeff_mk, PowerSeries.coeff_C]
  by_cases hn : n = 0 <;> simp [hn]

private theorem dilateInvertSeries_X (j : ℕ) :
    dilateInvertSeries j PowerSeries.X = PowerSeries.C (T (j : ℤ)) * PowerSeries.X := by
  apply PowerSeries.ext
  intro n
  simp only [dilateInvertSeries, PowerSeries.coeff_mk, PowerSeries.coeff_X,
    PowerSeries.coeff_C_mul]
  by_cases hn : n = 1 <;> simp [hn]

private theorem dilateInvertSeries_X_pow (j k : ℕ) :
    dilateInvertSeries j (PowerSeries.X ^ k) =
      PowerSeries.C ((T (j : ℤ)) ^ k) * PowerSeries.X ^ k := by
  induction k with
  | zero => simp [dilateInvertSeries_one]
  | succ k ih =>
    simp only [pow_succ, dilateInvertSeries_mul, ih, dilateInvertSeries_X, map_mul]
    ring

private theorem dilateInvertSeries_sum (j : ℕ) {ι : Type*} (s : Finset ι)
    (f : ι → PowerSeries ℤ[X]) :
    dilateInvertSeries j (∑ m ∈ s, f m) = ∑ m ∈ s, dilateInvertSeries j (f m) := by
  classical
  induction s using Finset.induction with
  | empty => simp [dilateInvertSeries_zero]
  | insert _ _ ha ih =>
    rw [Finset.sum_insert ha, dilateInvertSeries_add, ih, Finset.sum_insert ha]

private theorem constantCoeff_dilateInvert (j : ℕ) (f : PowerSeries ℤ[X])
    (h : PowerSeries.constantCoeff f = 1) :
    PowerSeries.constantCoeff (dilateInvertSeries j f) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, dilateInvertSeries, PowerSeries.coeff_mk,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, h]
  simp

private theorem dilateInvertSeries_invOfUnit (j : ℕ) (f : PowerSeries ℤ[X])
    (h : PowerSeries.constantCoeff f = 1) :
    dilateInvertSeries j (PowerSeries.invOfUnit f 1) =
      PowerSeries.invOfUnit (dilateInvertSeries j f) 1 := by
  have hc : PowerSeries.constantCoeff (dilateInvertSeries j f) = 1 :=
    constantCoeff_dilateInvert j f h
  have h2 : PowerSeries.constantCoeff f = ↑(1 : ℤ[X]ˣ) := by simpa using h
  have hmul : dilateInvertSeries j f * dilateInvertSeries j (PowerSeries.invOfUnit f 1) = 1 := by
    rw [← dilateInvertSeries_mul, PowerSeries.mul_invOfUnit f 1 h2, dilateInvertSeries_one]
  have key : PowerSeries.invOfUnit (dilateInvertSeries j f) 1 * dilateInvertSeries j f = 1 :=
    PowerSeries.invOfUnit_mul _ _ (by simpa using hc)
  calc dilateInvertSeries j (PowerSeries.invOfUnit f 1)
      = 1 * dilateInvertSeries j (PowerSeries.invOfUnit f 1) := (one_mul _).symm
    _ = (PowerSeries.invOfUnit (dilateInvertSeries j f) 1 * dilateInvertSeries j f) *
        dilateInvertSeries j (PowerSeries.invOfUnit f 1) := by rw [key]
    _ = PowerSeries.invOfUnit (dilateInvertSeries j f) 1 *
        (dilateInvertSeries j f * dilateInvertSeries j (PowerSeries.invOfUnit f 1)) := by
        rw [mul_assoc]
    _ = PowerSeries.invOfUnit (dilateInvertSeries j f) 1 := by rw [hmul, mul_one]

private theorem cSeries_eq_dilateInvert (i : ℕ) :
    cSeries i = dilateInvertSeries i
      (PowerSeries.mk fun m => areaDist (catalanGrowthWords m (i - 1))) := by
  apply PowerSeries.ext
  intro m
  simp only [cSeries, dilateInvertSeries, PowerSeries.coeff_mk]

-- The twisted area series, via the area generating function.
private theorem cSeries_eq_G (j : ℕ) (hj : 2 ≤ j) :
    cSeries j = PowerSeries.invOfUnit (dilateInvertSeries j (catalanGrowthDen (j - 1))) 1 *
      ∑ m ∈ Finset.Icc 1 (j - 1),
        PowerSeries.C (T (((j * (j - m) + m.choose 2 : ℕ) : ℤ) - (j.choose 2 : ℕ))) *
          PowerSeries.X ^ (j - m) * dilateInvertSeries j (catalanGrowthDen (m - 1)) := by
  have hj1 : 1 ≤ j - 1 := by omega
  rw [cSeries_eq_dilateInvert,
    catalanGrowthWords_areaDist_genFun (j - 1) hj1,
    dilateInvertSeries_mul, dilateInvertSeries_sum,
    dilateInvertSeries_invOfUnit j _ (constantCoeff_catalanGrowthDen (j - 1))]
  congr 1
  refine sum_congr rfl fun m hm => ?_
  rw [mem_Icc] at hm
  have hmj : m ≤ j := by omega
  have hchoose : m.choose 2 ≤ j.choose 2 := Nat.choose_le_choose 2 hmj
  have hj1' : j - 1 + 1 = j := Nat.sub_add_cancel (by omega : 1 ≤ j)
  have hexp : j - 1 - m + 1 = j - m := by omega
  rw [dilateInvertSeries_mul, dilateInvertSeries_mul, dilateInvertSeries_C,
    dilateInvertSeries_X_pow, toLaurent_X_pow, invert_T, hj1', hexp]
  have hT : (T (-(((j.choose 2 - m.choose 2 : ℕ) : ℤ))) * (T (j : ℤ)) ^ (j - m) :
      LaurentPolynomial ℤ) =
      T (((j * (j - m) + m.choose 2 : ℕ) : ℤ) - (j.choose 2 : ℕ)) := by
    rw [T_pow, ← T_add]
    congr 1
    simp only [Nat.cast_sub hchoose, Nat.cast_sub hmj, Nat.cast_add, Nat.cast_mul]
    ring
  have hC : (PowerSeries.C (T (-(((j.choose 2 - m.choose 2 : ℕ) : ℤ)))) *
        (PowerSeries.C ((T (j : ℤ)) ^ (j - m)) * PowerSeries.X ^ (j - m)) :
        PowerSeries (LaurentPolynomial ℤ)) =
      PowerSeries.C (T (((j * (j - m) + m.choose 2 : ℕ) : ℤ) - (j.choose 2 : ℕ))) *
        PowerSeries.X ^ (j - m) := by
    rw [← mul_assoc, ← map_mul, hT]
  rw [hC]

private theorem factorInner_eq (j : ℕ) (hj : 2 ≤ j) :
    factorInner j = PowerSeries.X * cSeries j := by
  rw [cSeries_eq_G j hj]
  exact mul_assoc _ _ _

private theorem coeff_X_mul_succ (f : PowerSeries (LaurentPolynomial ℤ)) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * f) = PowerSeries.coeff n f := by
  rw [show PowerSeries.X = PowerSeries.X ^ 1 from (pow_one _).symm]
  exact PowerSeries.coeff_X_pow_mul f 1 n

-- The convolution against the twisted area series is the recurrence sum.
private theorem coeff_cSeries_mul_bSeries (i n : ℕ) (hi : 2 ≤ i) (hin : i < n + 1) :
    PowerSeries.coeff n (cSeries i * bSeries i) =
      ∑ m ∈ Finset.Icc 1 (n + 1 - i - 1),
        T ((m * i : ℕ) : ℤ) * toLaurent (catalanMaxEndCapacityDist (n + 1 - m - 1) i) *
          invert (toLaurent (areaDist (catalanGrowthWords m (i - 1)))) := by
  have hidx : ∀ m, n + 1 - m - 1 = n - m := fun m => by omega
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Nat.succ_eq_add_one, hidx]
  have hsub : Finset.Icc 1 (n - i) ⊆ Finset.range (n + 1) := by
    intro a ha
    simp only [mem_Icc, mem_range] at ha ⊢
    omega
  have hC0 : PowerSeries.coeff 0 (cSeries i) = 0 := by
    simp [cSeries, PowerSeries.coeff_mk, areaDist_growth_zero]
  have hvan : ∀ a ∈ Finset.range (n + 1), a ∉ Finset.Icc 1 (n - i) →
      PowerSeries.coeff a (cSeries i) * PowerSeries.coeff (n - a) (bSeries i) = 0 := by
    intro a ha ham
    simp only [mem_Icc, not_and_or, Nat.not_le] at ham
    rcases ham with ha0 | hatail
    · have ha0' : a = 0 := by omega
      subst ha0'
      rw [hC0, zero_mul]
    · have hlt : n - a < i := by omega
      have hB : PowerSeries.coeff (n - a) (bSeries i) = 0 := by
        simp [bSeries, PowerSeries.coeff_mk, b_eq_zero_of_lt hlt]
      rw [hB, mul_zero]
  rw [← Finset.sum_subset hsub hvan]
  refine sum_congr rfl fun m hm => ?_
  simp only [cSeries, bSeries, PowerSeries.coeff_mk]
  rw [mul_comm i m]
  ring

-- The recurrence as an identity of power series.
private theorem key_equation (i : ℕ) (hi : 2 ≤ i) :
    bSeries i - PowerSeries.X ^ i =
      PowerSeries.X * bSeries i + PowerSeries.X * (bSeries (i - 1) - PowerSeries.X ^ (i - 1)) +
        PowerSeries.X * cSeries i * bSeries i := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    have hb0 : PowerSeries.coeff 0 (bSeries i) = 0 := by
      simp [bSeries, PowerSeries.coeff_mk, b_eq_zero_of_lt (show 0 < i by omega)]
    have hX0 : PowerSeries.coeff 0 (PowerSeries.X ^ i : PowerSeries (LaurentPolynomial ℤ)) = 0 := by
      simp [PowerSeries.coeff_X_pow, show (0 : ℕ) ≠ i by omega]
    have hXB : PowerSeries.coeff 0 (PowerSeries.X * bSeries i) = 0 :=
      PowerSeries.coeff_zero_X_mul _
    have hXB2 : PowerSeries.coeff 0
        (PowerSeries.X * (bSeries (i - 1) - PowerSeries.X ^ (i - 1))) = 0 :=
      PowerSeries.coeff_zero_X_mul _
    have hXCB : PowerSeries.coeff 0 (PowerSeries.X * cSeries i * bSeries i) = 0 := by
      rw [mul_assoc]
      exact PowerSeries.coeff_zero_X_mul _
    simp only [map_sub, map_add, hb0, hX0, hXB, hXB2, hXCB, sub_zero, add_zero]
  | succ n =>
    by_cases hle : n + 1 ≤ i
    · have hLHS : PowerSeries.coeff (n + 1) (bSeries i - PowerSeries.X ^ i) = 0 := by
        rw [map_sub]
        by_cases heq : n + 1 = i
        · subst heq
          simp [bSeries, PowerSeries.coeff_mk, b_diag_eq_one (by omega : 1 ≤ n + 1)]
        · have h0 : catalanMaxEndCapacityDist (n + 1) i = 0 := b_eq_zero_of_lt (by omega)
          simp [bSeries, PowerSeries.coeff_mk, h0, PowerSeries.coeff_X_pow, heq]
      have hR1 : PowerSeries.coeff (n + 1) (PowerSeries.X * bSeries i) = 0 := by
        rw [coeff_X_mul_succ]
        simp [bSeries, PowerSeries.coeff_mk, b_eq_zero_of_lt (show n < i by omega)]
      have hR2 : PowerSeries.coeff (n + 1)
          (PowerSeries.X * (bSeries (i - 1) - PowerSeries.X ^ (i - 1))) = 0 := by
        rw [coeff_X_mul_succ, map_sub]
        by_cases heq : n = i - 1
        · subst heq
          simp [bSeries, PowerSeries.coeff_mk, b_diag_eq_one (by omega : 1 ≤ i - 1)]
        · have h0 : catalanMaxEndCapacityDist n (i - 1) = 0 := b_eq_zero_of_lt (by omega)
          simp [bSeries, PowerSeries.coeff_mk, h0, PowerSeries.coeff_X_pow, heq]
      have hR3 : PowerSeries.coeff (n + 1) (PowerSeries.X * cSeries i * bSeries i) = 0 := by
        rw [mul_assoc, coeff_X_mul_succ, PowerSeries.coeff_mul]
        apply sum_eq_zero
        intro p hp
        rw [mem_antidiagonal] at hp
        have hB : PowerSeries.coeff p.2 (bSeries i) = 0 := by
          simp [bSeries, PowerSeries.coeff_mk, b_eq_zero_of_lt (show p.2 < i by omega)]
        rw [hB, mul_zero]
      simp only [hLHS, map_add, hR1, hR2, hR3, add_zero]
    · simp only [not_le] at hle
      have hLHS : PowerSeries.coeff (n + 1) (bSeries i - PowerSeries.X ^ i) =
          toLaurent (catalanMaxEndCapacityDist (n + 1) i) := by
        rw [map_sub]
        simp [bSeries, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow,
          show (n + 1 : ℕ) ≠ i by omega]
      have hR1 : PowerSeries.coeff (n + 1) (PowerSeries.X * bSeries i) =
          toLaurent (catalanMaxEndCapacityDist n i) := by
        simp only [coeff_X_mul_succ, bSeries, PowerSeries.coeff_mk]
      have hR2 : PowerSeries.coeff (n + 1)
          (PowerSeries.X * (bSeries (i - 1) - PowerSeries.X ^ (i - 1))) =
          toLaurent (catalanMaxEndCapacityDist n (i - 1)) := by
        simp only [coeff_X_mul_succ, map_sub, bSeries, PowerSeries.coeff_mk,
          PowerSeries.coeff_X_pow, ite_eq_right (show (n : ℕ) ≠ i - 1 by omega), sub_zero]
      have hR3 : PowerSeries.coeff (n + 1) (PowerSeries.X * cSeries i * bSeries i) =
          ∑ m ∈ Finset.Icc 1 (n + 1 - i - 1),
            T ((m * i : ℕ) : ℤ) * toLaurent (catalanMaxEndCapacityDist (n + 1 - m - 1) i) *
              invert (toLaurent (areaDist (catalanGrowthWords m (i - 1)))) := by
        rw [mul_assoc, coeff_X_mul_succ]
        exact coeff_cSeries_mul_bSeries i n hi hle
      have hrec := b_recurrence (n + 1) i (by omega) hle
      rw [Nat.add_sub_cancel] at hrec
      simp only [hLHS, map_add, hR1, hR2, hR3]
      exact hrec

private theorem constantCoeff_factor_base (i : ℕ) (hi : 2 ≤ i) :
    PowerSeries.constantCoeff (1 - PowerSeries.X - factorInner i) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, factorInner_eq i hi,
    map_sub, map_sub, PowerSeries.coeff_zero_X_mul]
  simp [PowerSeries.coeff_one, PowerSeries.coeff_X]

-- The series at level `i` in terms of the series at level `i - 1`.
private theorem step_eq (i : ℕ) (hi : 2 ≤ i) :
    bSeries i = PowerSeries.X * bSeries (i - 1) * factor i := by
  have hbase : PowerSeries.constantCoeff (1 - PowerSeries.X - factorInner i) = 1 :=
    constantCoeff_factor_base i hi
  have hunit : PowerSeries.constantCoeff
      ((1 - PowerSeries.X - factorInner i : PowerSeries (LaurentPolynomial ℤ))) =
      ↑(1 : (LaurentPolynomial ℤ)ˣ) := by
    rw [hbase]
    exact Units.val_one.symm
  have hXpow : PowerSeries.X * PowerSeries.X ^ (i - 1) =
      (PowerSeries.X ^ i : PowerSeries (LaurentPolynomial ℤ)) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ i)]
  have key := key_equation i hi
  have hmain : bSeries i * (1 - PowerSeries.X - PowerSeries.X * cSeries i) =
      PowerSeries.X * bSeries (i - 1) := by
    linear_combination key - hXpow
  rw [← factorInner_eq i hi] at hmain
  have hcancel : (1 - PowerSeries.X - factorInner i) * factor i = 1 := by
    change (1 - PowerSeries.X - factorInner i) *
      PowerSeries.invOfUnit (1 - PowerSeries.X - factorInner i) 1 = 1
    exact PowerSeries.mul_invOfUnit _ _ hunit
  have hfin : bSeries i * (1 - PowerSeries.X - factorInner i) * factor i =
      PowerSeries.X * bSeries (i - 1) * factor i := by rw [hmain]
  rw [mul_assoc, hcancel, mul_one] at hfin
  exact hfin

private theorem base_prod : (∏ j ∈ Finset.Icc 1 1, factor j) = factor 1 := by
  rw [Finset.Icc_self, Finset.prod_singleton]

private theorem base_factor :
    factor 1 = PowerSeries.invOfUnit (1 - PowerSeries.X) 1 := by
  have hempty : Finset.Icc 1 (1 - 1) = (∅ : Finset ℕ) := by decide
  unfold factor factorInner
  rw [hempty, sum_empty, mul_zero, sub_zero]

private theorem base_series :
    bSeries 1 = PowerSeries.X * PowerSeries.mk (fun _ => (1 : LaurentPolynomial ℤ)) := by
  apply PowerSeries.ext
  intro k
  cases k with
  | zero =>
    simp [bSeries, PowerSeries.coeff_mk, b_eq_zero_of_lt (show 0 < 1 by omega),
      PowerSeries.coeff_zero_X_mul]
  | succ k =>
    simp [bSeries, PowerSeries.coeff_mk, b_one_eq_one (show 1 ≤ k + 1 by omega)]

private theorem base_mk :
    PowerSeries.mk (fun _ => (1 : LaurentPolynomial ℤ)) =
      PowerSeries.invOfUnit (1 - PowerSeries.X) 1 := by
  have h1X : PowerSeries.constantCoeff (1 - PowerSeries.X : PowerSeries (LaurentPolynomial ℤ)) =
      1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X]
  have h1X' : PowerSeries.constantCoeff (1 - PowerSeries.X : PowerSeries (LaurentPolynomial ℤ)) =
      ↑(1 : (LaurentPolynomial ℤ)ˣ) := by
    rw [h1X]
    exact Units.val_one.symm
  have hmul : (1 - PowerSeries.X) * PowerSeries.mk (fun _ => (1 : LaurentPolynomial ℤ)) = 1 := by
    have hsub : (1 - PowerSeries.X : PowerSeries (LaurentPolynomial ℤ)) *
        PowerSeries.mk (fun _ => (1 : LaurentPolynomial ℤ)) =
        PowerSeries.mk (fun _ => (1 : LaurentPolynomial ℤ)) -
          PowerSeries.X * PowerSeries.mk (fun _ => (1 : LaurentPolynomial ℤ)) := by
      rw [sub_mul, one_mul]
    rw [hsub]
    apply PowerSeries.ext
    intro k
    rw [map_sub]
    cases k with
    | zero =>
      simp [PowerSeries.coeff_mk, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_one]
    | succ k =>
      simp [PowerSeries.coeff_mk, PowerSeries.coeff_one]
  calc PowerSeries.mk (fun _ => (1 : LaurentPolynomial ℤ))
      = 1 * PowerSeries.mk (fun _ => (1 : LaurentPolynomial ℤ)) := (one_mul _).symm
    _ = (PowerSeries.invOfUnit (1 - PowerSeries.X) 1 * (1 - PowerSeries.X)) *
        PowerSeries.mk (fun _ => (1 : LaurentPolynomial ℤ)) := by
        rw [PowerSeries.invOfUnit_mul _ _ h1X']
    _ = PowerSeries.invOfUnit (1 - PowerSeries.X) 1 *
        ((1 - PowerSeries.X) * PowerSeries.mk (fun _ => (1 : LaurentPolynomial ℤ))) := by
        rw [mul_assoc]
    _ = PowerSeries.invOfUnit (1 - PowerSeries.X) 1 := by rw [hmul, mul_one]

private theorem base_eq :
    bSeries 1 = PowerSeries.X ^ 1 * ∏ j ∈ Finset.Icc 1 1, factor j := by
  rw [base_prod, base_factor, base_series, base_mk, pow_one]

private theorem main_eq (i : ℕ) (hi : 1 ≤ i) :
    bSeries i = PowerSeries.X ^ i * ∏ j ∈ Finset.Icc 1 i, factor j := by
  induction i, hi using Nat.le_induction with
  | base => exact base_eq
  | succ i hi ih =>
    have hstep := step_eq (i + 1) (by omega)
    rw [Nat.add_sub_cancel] at hstep
    rw [hstep, ih, Finset.prod_Icc_succ_top (show (1 : ℕ) ≤ i + 1 by omega), pow_succ']
    ring

end catalanMaxEndCapacityDist_genFun

/-- **Generating function for the capacity of Catalan words ending in their largest letter.** For
natural numbers $n$ and $i$, let $b(n, i; q)$ be the capacity distribution of the Catalan words of
length $n$ that end in $i$ and have all letters at most $i$, viewed in $\mathbb{Z}[q, q^{-1}]$.
Let the formal power series $d_k(x; q)$ in $x$ over $\mathbb{Z}[q]$ be defined by $d_0 = 1$,
$d_1 = 1 - xq$, $d_2 = 1 - xq - xq^2$ and $d_k = (1 - xq^k)\, d_{k-1} - x^2 q^{2k-1} d_{k-3}$ for
$k \ge 3$. For a natural number $j$ and a power series $f(x; q)$ over $\mathbb{Z}[q]$ write
$f(q^j x; 1/q)$ for the series over $\mathbb{Z}[q, q^{-1}]$ whose coefficient of $x^n$ is
$q^{jn}$ times the coefficient of $x^n$ in $f$ with $q$ replaced by $q^{-1}$. For every natural
number $i \ge 1$, in formal power series in $x$ over $\mathbb{Z}[q, q^{-1}]$,
$$\sum_{n \ge 0} b(n, i; q)\, x^n = x^i \prod_{j=1}^{i} \Bigl(1 - x -
\frac{x}{d_{j-1}(q^j x; 1/q)} \sum_{m=1}^{j-1} x^{j-m} q^{j(j-m) + \binom{m}{2} - \binom{j}{2}}
d_{m-1}(q^j x; 1/q)\Bigr)^{-1}.$$

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Lemma 4 (`integers-2025-A5-lem-4`). -/
public theorem catalanMaxEndCapacityDist_genFun (i : ℕ) (hi : 1 ≤ i) :
    PowerSeries.mk (fun n => toLaurent (catalanMaxEndCapacityDist n i)) =
      PowerSeries.X ^ i * ∏ j ∈ Finset.Icc 1 i,
        PowerSeries.invOfUnit (1 - PowerSeries.X -
          PowerSeries.X *
            PowerSeries.invOfUnit (dilateInvertSeries j (catalanGrowthDen (j - 1))) 1 *
            ∑ m ∈ Finset.Icc 1 (j - 1),
              PowerSeries.C (T (((j * (j - m) + m.choose 2 : ℕ) : ℤ) - (j.choose 2 : ℕ))) *
                PowerSeries.X ^ (j - m) * dilateInvertSeries j (catalanGrowthDen (m - 1))) 1
    := by exact catalanMaxEndCapacityDist_genFun.main_eq i hi


end

end MetaMathlibExt
