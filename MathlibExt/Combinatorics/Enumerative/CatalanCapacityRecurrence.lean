/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Laurent
public import MathlibExt.Combinatorics.Enumerative.CatalanWordsCapacity

/-!
# Capacity recurrence for Catalan words

Delete the final letter `i`, then split at the rightmost remaining letter at least `i`, if there
is one. A nonempty intervening block of length `m` contributes `m * i - wordArea` to capacity.
-/

namespace MetaMathlibExt

open Finset Polynomial LaurentPolynomial

namespace catalanCapacityDist_recurrence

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

-- The prefix depths are unchanged if the last prefix letter bounds either block from above.
private theorem depth_append_left {p m : ℕ} (v : Fin (p + 1) → ℕ) (u : Fin m → ℕ)
    (h : (∀ a, v a ≤ v (Fin.last p)) ∨ (∀ b, u b ≤ v (Fin.last p))) (a : Fin (p + 1)) :
    depth (Fin.append v u) (a.castAdd m) = depth v a := by
  let w := Fin.append v u
  have hl : beforeHeight w (a.castAdd m) = beforeHeight v a := by
    apply eq_of_forall_ge_iff
    intro l
    simp only [beforeHeight, w, Finset.sup_le_iff, mem_filter, mem_univ, true_and,
      Fin.forall_fin_add (m := p + 1) (n := m), Fin.append_left, Fin.append_right,
      Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
    exact and_iff_left (fun b hb => by have := a.isLt; omega)
  have hr : afterHeight v a ≤ afterHeight w (a.castAdd m) := by
    apply Finset.sup_le
    intro b hb
    have hk : a.castAdd m < b.castAdd m := (mem_filter.mp hb).2
    simpa only [w, Fin.append_left] using
      (Finset.le_sup (f := w) (mem_filter.mpr ⟨mem_univ (b.castAdd m), hk⟩))
  change min (beforeHeight w (a.castAdd m)) (afterHeight w (a.castAdd m)) - w (a.castAdd m) = _
  have hw : w (a.castAdd m) = v a := Fin.append_left ..
  rw [hl, hw]
  rcases (Fin.le_last a).lt_or_eq with ha | rfl
  · have hlast : v (Fin.last p) ≤ afterHeight v a :=
      Finset.le_sup (mem_filter.mpr ⟨mem_univ _, ha⟩)
    change _ = min (beforeHeight v a) (afterHeight v a) - v a
    rcases h with hv | hu
    · have hv' : beforeHeight v a ≤ v (Fin.last p) := Finset.sup_le fun b _ => hv b
      rw [min_eq_left (hv'.trans (hlast.trans hr)), min_eq_left (hv'.trans hlast)]
    · have he : afterHeight w (a.castAdd m) = afterHeight v a := by
        refine le_antisymm ?_ hr
        simp only [afterHeight, w, Finset.sup_le_iff, mem_filter, mem_univ, true_and,
          Fin.forall_fin_add (m := p + 1) (n := m), Fin.append_left, Fin.append_right,
          Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
        exact ⟨fun b hb => Finset.le_sup (mem_filter.mpr ⟨mem_univ _, hb⟩),
          fun b _ => (hu b).trans hlast⟩
      rw [he]
  · rw [depth_last]
    apply Nat.sub_eq_zero_of_le
    rcases h with hv | hu
    · exact (min_le_left _ _).trans (Finset.sup_le fun b _ => hv b)
    · refine (min_le_right _ _).trans ?_
      simp only [afterHeight, w, Finset.sup_le_iff, mem_filter, mem_univ, true_and,
        Fin.forall_fin_add (m := p + 1) (n := m), Fin.append_left, Fin.append_right,
        Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, Fin.val_last]
      exact ⟨fun b hb => by have := b.isLt; omega, fun b _ => hu b⟩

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
    let l := (Fin.last p).castAdd (m + 1)
    let r := (Fin.last m).natAdd (p + 1)
    have hl : l < k := by simp [l, k, Fin.lt_def]; omega
    have hr : k < r := by simp [k, r, Fin.lt_def]
    have hL : i ≤ beforeHeight w k := hv.trans (by
      simpa only [w, l, Fin.append_left] using
        (Finset.le_sup (f := w) (mem_filter.mpr ⟨mem_univ l, hl⟩)))
    have hR : afterHeight w k = i := by
      apply le_antisymm
      · simp only [afterHeight, w, Finset.sup_le_iff, mem_filter, mem_univ, true_and,
          Fin.forall_fin_add (m := p + 1) (n := m + 1), Fin.append_left, Fin.append_right,
          Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
        refine ⟨fun a ha => ?_, fun b' _ => ht b'⟩
        have := a.isLt
        simp [k] at ha
        omega
      · simpa only [w, r, Fin.append_right, t, Fin.snoc_last] using
          (Finset.le_sup (f := w) (mem_filter.mpr ⟨mem_univ r, hr⟩))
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

private theorem last_le_length {n : ℕ} {w : Fin (n + 1) → ℕ} (hw : w ∈ catalanWords (n + 1)) :
    w (Fin.last n) ≤ n + 1 := by
  simp only [catalanWords, mem_filter, Fintype.mem_piFinset, mem_Icc] at hw
  exact (hw.1 _).2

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

private def precedingWords (n i : ℕ) : Finset (Fin (n + 1) → ℕ) :=
  (catalanWords (n + 1)).filter fun w => i ≤ w (Fin.last n) + 1

private theorem mem_snoc_ending {n i : ℕ} (hi : 1 ≤ i) (v : Fin (n + 1) → ℕ) :
    Fin.snoc (α := fun _ => ℕ) v i ∈ wordsEndingIn (catalanWords (n + 2)) i ↔
      v ∈ precedingWords n i := by
  let u : Fin 1 → ℕ := fun _ => i
  have e : Fin.append v u = Fin.snoc (α := fun _ => ℕ) v i := Fin.append_right_eq_snoc ..
  rw [ending_succ, mem_filter, Fin.snoc_last, ← e, append_mem (m := 0)]
  simp [u, hi, precedingWords]

private noncomputable def snocWeight {n : ℕ} (i : ℕ) (w : Fin (n + 1) → ℕ) : LaurentPolynomial ℤ :=
  T (wordCapacity (Fin.snoc (α := fun _ => ℕ) w i) : ℤ)

private theorem dist_eq_sum_snoc {n i : ℕ} (hi : 1 ≤ i) :
    toLaurent (catalanCapacityDist (n + 2) i) =
      ∑ v ∈ precedingWords n i, snocWeight i v := by
  simp only [catalanCapacityDist, capacityDist, map_sum, toLaurent_X_pow]
  symm
  refine Finset.sum_nbij' (Fin.snoc (α := fun _ => ℕ) · i) Fin.init ?_ ?_ ?_ ?_ ?_
  · exact fun w hw => (mem_snoc_ending hi w).mpr hw
  · intro w hw
    have hlast := (mem_wordsEndingIn_iff.mp hw).2
    obtain ⟨_, hl⟩ := hlast
    apply (mem_snoc_ending hi _).mp
    have e : Fin.snoc (α := fun _ => ℕ) (Fin.init w) i = w := by
      have h : w (Fin.last (n + 1)) = i := hl
      rw [← h, Fin.snoc_init_self]
    rwa [e]
  · exact fun w _ => Fin.init_snoc ..
  · intro w hw
    rw [ending_succ, mem_filter] at hw
    rw [← hw.2, Fin.snoc_init_self]
  · exact fun _ _ => rfl

private def tallWords (n i : ℕ) : Finset (Fin (n + 1) → ℕ) :=
  (catalanWords (n + 1)).filter fun w => i ≤ w (Fin.last n)

private theorem sum_tall (n i : ℕ) :
    (∑ w ∈ tallWords n i, (T (wordCapacity w : ℤ) : LaurentPolynomial ℤ)) =
      ∑ j ∈ Icc i (n + 1), toLaurent (catalanCapacityDist (n + 1) j) := by
  simp only [catalanCapacityDist, ending_succ, capacityDist, map_sum, toLaurent_X_pow]
  symm
  calc
    _ = ∑ j ∈ Icc i (n + 1), ∑ w ∈ (tallWords n i).filter (fun w => w (Fin.last n) = j),
        (T (wordCapacity w : ℤ) : LaurentPolynomial ℤ) := by
      refine sum_congr rfl fun j hj => ?_
      have hij := (mem_Icc.mp hj).1
      rw [tallWords, filter_filter]
      exact sum_congr (filter_congr fun w _ => ⟨fun h => ⟨h ▸ hij, h⟩, And.right⟩) (fun _ _ => rfl)
    _ = _ := by
      refine Finset.sum_fiberwise_of_maps_to (s := tallWords n i) (t := Icc i (n + 1))
        (g := fun w => w (Fin.last n)) ?_ _
      intro w hw
      have h : w ∈ catalanWords (n + 1) ∧ i ≤ w (Fin.last n) := by
        simpa only [tallWords, mem_filter] using hw
      exact mem_Icc.mpr ⟨h.2, last_le_length h.1⟩

private def IsGap {n : ℕ} (i m : ℕ) (w : Fin (n + 1) → ℕ) : Prop :=
  ∃ k : Fin (n + 1), k.val + m = n ∧ i ≤ w k ∧ ∀ a, k < a → w a < i

private noncomputable def gapWords (n i m : ℕ) : Finset (Fin (n + 1) → ℕ) := by
  classical
  exact (precedingWords n i).filter (IsGap i m)

private noncomputable def lowWords (n i : ℕ) : Finset (Fin (n + 1) → ℕ) :=
  (precedingWords n i).filter fun w => ∀ k, w k < i

private theorem gap_zero (n i : ℕ) : gapWords n i 0 = tallWords n i := by
  classical
  ext w
  simp only [gapWords, precedingWords, tallWords, mem_filter, IsGap, Nat.add_zero]
  constructor
  · rintro ⟨⟨hw, _⟩, k, hk, hki, _⟩
    have e : k = Fin.last n := Fin.ext hk
    exact ⟨hw, e ▸ hki⟩
  · rintro ⟨hw, hi⟩
    exact ⟨⟨hw, hi.trans (Nat.le_succ _)⟩, Fin.last n, rfl, hi,
      fun a ha => ((Fin.le_last a).not_gt ha).elim⟩

private theorem sum_gap_zero (n i : ℕ) :
    (∑ w ∈ gapWords n i 0, snocWeight i w) =
      ∑ j ∈ Icc i (n + 1), toLaurent (catalanCapacityDist (n + 1) j) := by
  rw [gap_zero, ← sum_tall]
  refine sum_congr rfl fun w hw => ?_
  rw [snocWeight, capacity_snoc w i (Or.inr (mem_filter.mp hw).2)]

private theorem lowWords_eq (n i : ℕ) :
    lowWords n i = wordsBoundedBy (wordsEndingIn (catalanWords (n + 1)) (i - 1)) (i - 1) := by
  ext w
  simp only [lowWords, precedingWords, wordsBoundedBy, ending_succ, mem_filter]
  constructor
  · rintro ⟨⟨hw, hl⟩, ha⟩
    have := ha (Fin.last n)
    exact ⟨⟨hw, by omega⟩, fun k => by have := ha k; omega⟩
  · rintro ⟨⟨hw, hl⟩, ha⟩
    have hp := ((mem_catalanWords_iff w).mp hw).1 (Fin.last n)
    exact ⟨⟨hw, by omega⟩, fun k => by have := ha k; omega⟩

private theorem sum_low (n i : ℕ) :
    (∑ w ∈ lowWords n i, snocWeight i w) =
      toLaurent (catalanMaxEndCapacityDist (n + 1) (i - 1)) := by
  simp only [catalanMaxEndCapacityDist, capacityDist, map_sum, toLaurent_X_pow, ← lowWords_eq]
  refine sum_congr rfl fun w hw => ?_
  rw [lowWords_eq, wordsBoundedBy, ending_succ] at hw
  obtain ⟨hw, hbound⟩ := mem_filter.mp hw
  have e := (mem_filter.mp hw).2
  rw [snocWeight, capacity_snoc w i (Or.inl fun k => e.symm ▸ hbound k)]

private theorem height_le_index {n : ℕ} {w : Fin n → ℕ} (hw : w ∈ catalanWords n) (k : Fin n) :
    w k ≤ k.val + 1 := by
  obtain ⟨_, hzero, hstep⟩ := (mem_catalanWords_iff w).mp hw
  induction h : k.val generalizing k with
  | zero => rw [hzero k h]
  | succ j ih =>
    let a : Fin n := ⟨j, by have := k.isLt; omega⟩
    exact (hstep a k h).trans (Nat.succ_le_succ (ih a rfl))

-- The rightmost tall position singles out a unique gap length, including the empty gap.
private theorem gap_unique {n i m m' : ℕ} {w : Fin (n + 1) → ℕ}
    (hm : IsGap i m w) (hm' : IsGap i m' w) : m = m' := by
  obtain ⟨k, hk, ht, hlow⟩ := hm
  obtain ⟨k', hk', ht', hlow'⟩ := hm'
  rcases lt_trichotomy k k' with h | rfl | h
  · exact ((hlow k' h).not_ge ht').elim
  · omega
  · exact ((hlow' k h).not_ge ht).elim

private theorem preceding_partition (n i : ℕ) :
    precedingWords n i = lowWords n i ∪ (Icc 0 (n + 1 - i)).biUnion (gapWords n i) := by
  classical
  ext w
  constructor
  · intro hw
    let s := (univ : Finset (Fin (n + 1))).filter fun k => i ≤ w k
    by_cases hs : s.Nonempty
    · let k := s.max' hs
      have ht : i ≤ w k := (mem_filter.mp (max'_mem s hs)).2
      have hkl : i ≤ k.val + 1 := ht.trans (height_le_index (mem_filter.mp hw).1 k)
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
    (∑ w ∈ precedingWords n i, snocWeight i w) =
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
      v ∈ tallWords p i ∧ u ∈ catalanGrowthWords (m + 1) (i - 1) := by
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
      change p < p + 1 + b.val
      omega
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
  simp only [gapWords, precedingWords, tallWords, mem_filter, hgap, ht, hmem, growth_mem]
  constructor
  · rintro ⟨⟨⟨hv, hpos, hstep, _⟩, hlast⟩, hj, hlt⟩
    exact ⟨⟨hv, hj⟩, fun b => ⟨hpos b, by have := hlt b; omega⟩, hstep,
      by have := hlt (Fin.last m); omega⟩
  · rintro ⟨⟨hv, hj⟩, hpos, hstep, hlast⟩
    have hi : 1 < i := by have := (hpos (Fin.last m)).1; omega
    exact ⟨⟨⟨hv, fun b => (hpos b).1, hstep, by have := (hpos 0).2; omega⟩, by omega⟩,
      hj, fun b => by have := (hpos b).2; omega⟩

private theorem area_le_mul {m i : ℕ} (u : Fin m → ℕ) (hu : ∀ b, u b ≤ i) :
    wordArea u ≤ m * i := by
  calc
    wordArea u ≤ ∑ _ : Fin m, i := sum_le_sum fun b _ => hu b
    _ = _ := by simp

private theorem sum_gap_pos (p m i : ℕ) :
    (∑ w ∈ gapWords (p + 1 + m) i (m + 1), snocWeight i w) =
      ∑ j ∈ Icc i (p + 1), T (((m + 1) * i : ℕ) : ℤ) *
        toLaurent (catalanCapacityDist (p + 1) j) *
          invert (toLaurent (areaDist (catalanGrowthWords (m + 1) (i - 1)))) := by
  let S := tallWords p i
  let U := catalanGrowthWords (m + 1) (i - 1)
  let L : LaurentPolynomial ℤ := T (((m + 1) * i : ℕ) : ℤ)
  have h := sum_tall p i
  change (∑ v ∈ S, (T (wordCapacity v : ℤ) : LaurentPolynomial ℤ)) = _ at h
  rw [← sum_mul, ← mul_sum, ← h]
  change _ = L * (∑ v ∈ S, (T (wordCapacity v : ℤ) : LaurentPolynomial ℤ)) *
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
    have hv : i ≤ v (Fin.last p) := (mem_filter.mp hm.1).2
    have hu' : ∀ b, u b ≤ i := fun b => (((growth_mem u).mp hm.2).1 b).2.trans (Nat.sub_le ..)
    have ha := area_le_mul u hu'
    simp only [snocWeight, capacity_append_snoc v u hv hu', Nat.cast_add, Nat.cast_sub ha, L,
      ← T_add]
    congr 1
    abel

private theorem sum_gap (n i m : ℕ) (hi : 1 < i) (hm : m ∈ Icc 1 (n + 1 - i)) :
    (∑ w ∈ gapWords n i m, snocWeight i w) =
      ∑ j ∈ Icc i (n + 1 - m), T ((m * i : ℕ) : ℤ) *
        toLaurent (catalanCapacityDist (n + 1 - m) j) *
          invert (toLaurent (areaDist (catalanGrowthWords m (i - 1)))) := by
  rw [mem_Icc] at hm
  have h : n + 1 - m + (m - 1) = n := by omega
  have h' : n + 1 - m = (n - m) + 1 := by omega
  have hs : (m - 1) + 1 = m := by omega
  have e := sum_gap_pos (n - m) (m - 1) i
  rwa [← h', hs, h] at e

end catalanCapacityDist_recurrence

open catalanCapacityDist_recurrence in
/-- **Recurrence for the capacity distribution on Catalan words.** Write $a(n, i)$ for the
capacity distribution of the Catalan words of length $n$ ending in $i$, $b(n, i)$ for that of
those Catalan words of length $n$ ending in $i$ whose largest letter is $i$, and $c(m, j)$ for the
area distribution of the set $\mathcal{C}_{m,j}$ of words of length $m$ over $\{1, \dots, j\}$
ending in $j$ in which each letter is at most one more than the letter before it. For
$1 < i < n$, in the Laurent polynomial ring $\mathbb{Z}[q, q^{-1}]$,
$$
a(n,i) = b(n-1,i-1) + \sum_{j=i}^{n-1} a(n-1,j) +
\sum_{m=1}^{n-i-1} \sum_{j=i}^{n-m-1} q^{mi} \, a(n-m-1,j) \, c(m,i-1;1/q),
$$
where $c(m, i-1; 1/q)$ is the image of $c(m, i-1)$ under $q \mapsto q^{-1}$.

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Lemma 2 (`integers-2025-A5-lem-2`). -/
public theorem catalanCapacityDist_recurrence (n i : ℕ) (hi : 1 < i) (hin : i < n) :
    toLaurent (catalanCapacityDist n i) =
      toLaurent (catalanMaxEndCapacityDist (n - 1) (i - 1)) +
        ∑ j ∈ Finset.Icc i (n - 1), toLaurent (catalanCapacityDist (n - 1) j) +
        ∑ m ∈ Finset.Icc 1 (n - i - 1), ∑ j ∈ Finset.Icc i (n - m - 1),
          T ((m * i : ℕ) : ℤ) * toLaurent (catalanCapacityDist (n - m - 1) j) *
            invert (toLaurent (areaDist (catalanGrowthWords m (i - 1)))) := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  rw [dist_eq_sum_snoc (by omega : 1 ≤ i), sum_partition, sum_low]
  have hIcc : Icc 0 (k + 1 - i) = insert 0 (Icc 1 (k + 1 - i)) := by
    ext m
    simp only [mem_Icc, mem_insert]
    omega
  rw [hIcc, sum_insert (by simp), sum_gap_zero, ← add_assoc]
  simp only [show k + 2 - 1 = k + 1 by omega,
    show k + 2 - i - 1 = k + 1 - i by omega,
    show ∀ m, k + 2 - m - 1 = k + 1 - m from fun m => by omega]
  congr 1
  exact sum_congr rfl fun m hm => sum_gap k i m hi hm

end MetaMathlibExt
