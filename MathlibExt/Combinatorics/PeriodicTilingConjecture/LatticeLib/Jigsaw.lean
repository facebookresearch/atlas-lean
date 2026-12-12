/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PeriodicTilingConjecture.Defs

/-!
# Jigsaw tiles in `ℤ^ι`

Rigid "jigsaw" tiles in the spirit of T. Meyerovitch, S. Sanadhya and Y. Solomon, *A note on
reduction of tiling problems* (arXiv:2211.07140), Lemma 2.1. The tile `tile i₀ K w n` is the box
`[0, N)^ι` (with `N = side K`) from which `n` dominoes `{dent k, dent k + step k}` are removed and
re-attached at `dent k + N • w k`. The dominoes lie on one line in direction `i₀` and have
pairwise different lengths, so a hole can only be filled by the matching bump; this is the
content of `exists_witness`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PeriodicTiling.LatticeLib.Jigsaw

variable {ι : Type*} [DecidableEq ι]

/-- The side length `N = (2K + 2)(K + 3)` of the box. -/
def side (K : ℕ) : ℤ := (2 * K + 2) * (K + 3)

/-- The first cell of the `k`-th domino: all coordinates are `2`, except coordinate `i₀`, which is
`2 + (2K + 2)(k + 1)`. -/
def dent (i₀ : ι) (K k : ℕ) : ι → ℤ := fun i => if i = i₀ then 2 + (2 * K + 2) * (k + 1) else 2

/-- The vector from the first to the second cell of the `k`-th domino. -/
def step (i₀ : ι) (k : ℕ) : ι → ℤ := Pi.single i₀ ((k : ℤ) + 1)

/-- The box `[0, N)^ι`. -/
def box (N : ℤ) : Set (ι → ℤ) := {x | ∀ i, 0 ≤ x i ∧ x i < N}

/-- The cells of the first `n` dominoes. -/
def dents (i₀ : ι) (K n : ℕ) : Set (ι → ℤ) :=
  {x | ∃ k < n, x = dent i₀ K k ∨ x = dent i₀ K k + step i₀ k}

/-- The first `n` dominoes, translated by `side K • w k`. -/
def bumps (i₀ : ι) (K : ℕ) (w : ℕ → ι → ℤ) (n : ℕ) : Set (ι → ℤ) :=
  {x | ∃ k < n, x = dent i₀ K k + side K • w k ∨ x = dent i₀ K k + side K • w k + step i₀ k}

/-- The jigsaw tile with `n` features: the box with the first `n` dominoes moved by
`side K • w k`. -/
def tile (i₀ : ι) (K : ℕ) (w : ℕ → ι → ℤ) (n : ℕ) : Set (ι → ℤ) :=
  (box (side K) \ dents i₀ K n) ∪ bumps i₀ K w n

variable {i₀ i₁ : ι} {K : ℕ} {w : ℕ → ι → ℤ}

/-- The side length is positive. -/
theorem side_pos (K : ℕ) : 0 < side K := by unfold side; positivity

/-- The coordinate `i₀` of the first cell of the `k`-th domino. -/
theorem dent_apply_self (k : ℕ) : dent i₀ K k i₀ = 2 + (2 * K + 2) * (k + 1) := by
  simp [dent]

/-- The coordinates other than `i₀` of the first cell of a domino are `2`. -/
theorem dent_apply_of_ne {i : ι} (k : ℕ) (h : i ≠ i₀) : dent i₀ K k i = 2 := by
  simp [dent, h]

/-- A point of the line through the dominoes, at offset `c` from the start of the `k`-th domino,
lies in the box provided `k < K` and `|c| ≤ K + 1`. -/
theorem dent_add_single_mem_box {k : ℕ} (hk : k < K) {c : ℤ} (hc1 : -(K + 1 : ℤ) ≤ c)
    (hc2 : c ≤ K + 1) : dent i₀ K k + Pi.single i₀ c ∈ box (side K) := by
  intro i
  have hk' : (k : ℤ) + 1 ≤ K := by exact_mod_cast hk
  by_cases hi : i = i₀
  · subst hi
    simp only [Pi.add_apply, dent_apply_self, Pi.single_eq_same, side]
    constructor <;> nlinarith
  · simp only [Pi.add_apply, dent_apply_of_ne k hi, Pi.single_eq_of_ne hi, add_zero, side]
    constructor <;> nlinarith

/-- A point of the line through the dominoes at offset `c ∉ {0, k + 1}`, `|c| ≤ K + 1`, from the
start of the `k`-th domino is not a domino cell. -/
theorem dent_add_single_notMem_dents {k : ℕ} (hk : k < K) {c : ℤ} (hc1 : -(K + 1 : ℤ) ≤ c)
    (hc2 : c ≤ K + 1) (h0 : c ≠ 0) (hk1 : c ≠ k + 1) (n : ℕ) (hn : n ≤ K) :
    dent i₀ K k + Pi.single i₀ c ∉ dents i₀ K n := by
  rintro ⟨k', hk', h⟩
  have hk'' : (k' : ℤ) + 1 ≤ K := by exact_mod_cast (lt_of_lt_of_le hk' hn)
  have hkK : (k : ℤ) + 1 ≤ K := by exact_mod_cast hk
  have key : ∀ e : ℤ, (e = 0 ∨ e = k' + 1) →
      2 + (2 * K + 2) * (k + 1) + c = 2 + (2 * K + 2) * (k' + 1) + e → False := by
    intro e he heq
    rcases lt_trichotomy (k : ℤ) k' with hlt | heq' | hgt
    · rcases he with rfl | rfl <;> nlinarith
    · rw [heq'] at heq
      rcases he with rfl | rfl
      · exact h0 (by linarith)
      · exact hk1 (by rw [heq']; linarith)
    · rcases he with rfl | rfl <;> nlinarith
  rcases h with h | h
  · have := congrFun h i₀
    simp only [Pi.add_apply, dent_apply_self, Pi.single_eq_same] at this
    exact key 0 (Or.inl rfl) (by linarith)
  · have := congrFun h i₀
    simp only [Pi.add_apply, dent_apply_self, Pi.single_eq_same, step] at this
    exact key _ (Or.inr rfl) this

/-- The cells of the first `K` dominoes lie in the box. -/
theorem dents_subset_box {n : ℕ} (hn : n ≤ K) : dents i₀ K n ⊆ box (side K) := by
  rintro x ⟨k, hk, rfl | rfl⟩
  · have := dent_add_single_mem_box (i₀ := i₀) (lt_of_lt_of_le hk hn) (c := 0) (by linarith)
      (by positivity)
    simpa using this
  · exact dent_add_single_mem_box (lt_of_lt_of_le hk hn) (by linarith) (by
      have : (k : ℤ) + 1 ≤ K := by exact_mod_cast (lt_of_lt_of_le hk hn)
      linarith)

/-- Every domino cell has coordinate `2` in each direction other than `i₀`. -/
theorem apply_of_mem_dents {x : ι → ℤ} {n : ℕ} (hx : x ∈ dents i₀ K n) (hi : i₁ ≠ i₀) :
    x i₁ = 2 := by
  obtain ⟨k, -, rfl | rfl⟩ := hx
  · exact dent_apply_of_ne k hi
  · simp [dent_apply_of_ne k hi, step, Pi.single_eq_of_ne hi]

omit [DecidableEq ι] in
/-- Division with remainder in `ℤ^ι`: if `N • u + r = N • u' + r'` with `r, r'` in the box
`[0, N)^ι`, then `u = u'` and `r = r'`. -/
theorem eq_of_smul_add_eq {N : ℤ} {u u' r r' : ι → ℤ} (hr : r ∈ box N) (hr' : r' ∈ box N)
    (h : N • u + r = N • u' + r') : u = u' ∧ r = r' := by
  have key : ∀ i, u i = u' i ∧ r i = r' i := by
    intro i
    have hi := congrFun h i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    obtain ⟨h1, h2⟩ := hr i
    obtain ⟨h3, h4⟩ := hr' i
    have hN : 0 < N := lt_of_le_of_lt h1 h2
    have e1 : (N * u i + r i) / N = u i := by
      rw [add_comm, Int.add_mul_ediv_left _ _ hN.ne', Int.ediv_eq_zero_of_lt h1 h2, zero_add]
    have e2 : (N * u' i + r' i) / N = u' i := by
      rw [add_comm, Int.add_mul_ediv_left _ _ hN.ne', Int.ediv_eq_zero_of_lt h3 h4, zero_add]
    have hu : u i = u' i := by rw [← e1, ← e2, hi]
    exact ⟨hu, by rw [hu] at hi; linarith⟩
  exact ⟨funext fun i => (key i).1, funext fun i => (key i).2⟩

omit [DecidableEq ι] in
/-- Every point of `ℤ^ι` is `N • u + r` with `r` in the box `[0, N)^ι`. -/
theorem exists_smul_add {N : ℤ} (hN : 0 < N) (z : ι → ℤ) :
    ∃ u r, r ∈ box N ∧ z = N • u + r := by
  refine ⟨fun i => z i / N, fun i => z i % N, fun i => ⟨Int.emod_nonneg _ hN.ne',
    Int.emod_lt_of_pos _ hN⟩, funext fun i => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact (Int.mul_ediv_add_emod (z i) N).symm

/-- The points of the jigsaw tile: a box point that is not a domino cell, or a moved domino
cell. -/
theorem mem_tile {x : ι → ℤ} {n : ℕ} :
    x ∈ tile i₀ K w n ↔ (x ∈ box (side K) ∧ x ∉ dents i₀ K n) ∨
      ∃ k < n, x = side K • w k + dent i₀ K k ∨ x = side K • w k + (dent i₀ K k + step i₀ k) := by
  simp only [tile, Set.mem_union, Set.mem_sdiff, bumps, Set.mem_ofPred_eq]
  refine or_congr Iff.rfl (exists_congr fun k => and_congr Iff.rfl (or_congr ?_ ?_)) <;>
    constructor <;> intro h <;> rw [h] <;> abel

/-- **Rigidity of the dominoes.** Let `p = dent k₀` be the first cell of a domino of a tile with
`n` features. For every point `τ` of a tile with `n'` features other than the matching moved
cell `dent k₀ + N • w k₀`, some translate by `y` puts `p + y` into the first tile and `τ + y` into
the second. Hence in a tiling the hole at `p` can only be filled by the matching bump. -/
theorem exists_witness (hi : i₁ ≠ i₀) {n n' k₀ : ℕ} (hn : n ≤ K) (hn' : n' ≤ K) (hk₀ : k₀ < n)
    {τ : ι → ℤ} (hτ : τ ∈ tile i₀ K w n')
    (hne : ¬ (τ = side K • w k₀ + dent i₀ K k₀ ∧ k₀ < n')) :
    ∃ y, dent i₀ K k₀ + y ∈ tile i₀ K w n ∧ τ + y ∈ tile i₀ K w n' := by
  have hk₀K : k₀ < K := lt_of_lt_of_le hk₀ hn
  have hK1 : (k₀ : ℤ) + 1 ≤ K := by exact_mod_cast hk₀K
  have hN : side K = (2 * K + 2) * (K + 3) := rfl
  rcases mem_tile.mp hτ with ⟨hb, hd⟩ | ⟨k, hk, rfl | rfl⟩
  · -- `τ` is a box point: move by `±e_{i₁}`.
    obtain ⟨t0, t1⟩ := hb i₁
    have hN6 : 6 ≤ side K := by rw [hN]; nlinarith
    have : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ 0 ≤ τ i₁ + s ∧ τ i₁ + s < side K ∧ τ i₁ + s ≠ 2 := by
      by_cases h1 : τ i₁ + 1 < side K ∧ τ i₁ + 1 ≠ 2
      · exact ⟨1, Or.inl rfl, by linarith, h1.1, h1.2⟩
      · refine ⟨-1, Or.inr rfl, ?_, by linarith, ?_⟩ <;>
        · rw [not_and_or] at h1
          rcases h1 with h1 | h1 <;> push Not at h1 <;> omega
    obtain ⟨s, hs, s0, s1, s2⟩ := this
    refine ⟨Pi.single i₁ s, mem_tile.mpr (Or.inl ⟨?_, ?_⟩), mem_tile.mpr (Or.inl ⟨?_, ?_⟩)⟩
    · intro i
      by_cases hii : i = i₁
      · subst hii
        simp only [Pi.add_apply, dent_apply_of_ne k₀ hi, Pi.single_eq_same]
        rcases hs with rfl | rfl <;> constructor <;> linarith
      · have := dent_add_single_mem_box (i₀ := i₀) hk₀K (c := 0) (by linarith) (by positivity) i
        simpa [Pi.single_eq_of_ne hii] using this
    · intro hmem
      have := apply_of_mem_dents hmem hi
      simp only [Pi.add_apply, dent_apply_of_ne k₀ hi, Pi.single_eq_same] at this
      rcases hs with rfl | rfl <;> linarith
    · intro i
      by_cases hii : i = i₁
      · subst hii; simp only [Pi.add_apply, Pi.single_eq_same]; exact ⟨s0, s1⟩
      · simpa [Pi.single_eq_of_ne hii] using hb i
    · intro hmem
      have := apply_of_mem_dents hmem hi
      simp only [Pi.add_apply, Pi.single_eq_same] at this
      exact s2 this
  · -- `τ` is the first cell of a moved domino `k ≠ k₀`: move by `step k`.
    have hkk : k ≠ k₀ := fun h => hne ⟨by rw [h], h ▸ hk⟩
    have hkK : (k : ℤ) + 1 ≤ K := by exact_mod_cast (lt_of_lt_of_le hk hn')
    refine ⟨step i₀ k, mem_tile.mpr (Or.inl ⟨?_, ?_⟩), mem_tile.mpr (Or.inr ⟨k, hk, Or.inr ?_⟩)⟩
    · exact dent_add_single_mem_box hk₀K (by linarith) (by linarith)
    · refine dent_add_single_notMem_dents hk₀K (by linarith) (by linarith) (by positivity) ?_ n hn
      intro h; exact hkk (by exact_mod_cast (by linarith : (k : ℤ) = k₀))
    · abel
  · -- `τ` is the second cell of a moved domino: move by `-step k`.
    have hkK : (k : ℤ) + 1 ≤ K := by exact_mod_cast (lt_of_lt_of_le hk hn')
    refine ⟨-step i₀ k, mem_tile.mpr (Or.inl ⟨?_, ?_⟩), mem_tile.mpr (Or.inr ⟨k, hk, Or.inl ?_⟩)⟩
    · have := dent_add_single_mem_box (i₀ := i₀) hk₀K (c := -((k : ℤ) + 1)) (by linarith)
        (by linarith)
      rw [step, ← Pi.single_neg]; exact this
    · have := dent_add_single_notMem_dents (i₀ := i₀) hk₀K (c := -((k : ℤ) + 1)) (by linarith)
        (by linarith) (by linarith) (by linarith) n hn
      rw [step, ← Pi.single_neg]; exact this
    · abel

/-- Every domino cell has coordinate at least `2` in direction `i₀`. -/
theorem two_le_of_mem_dents {x : ι → ℤ} {n : ℕ} (hx : x ∈ dents i₀ K n) : 2 ≤ x i₀ := by
  obtain ⟨k, -, rfl | rfl⟩ := hx
  · rw [dent_apply_self]
    have : (0 : ℤ) ≤ (2 * K + 2) * (k + 1) := by positivity
    linarith
  · simp only [Pi.add_apply, dent_apply_self, step, Pi.single_eq_same]
    have : (0 : ℤ) ≤ (2 * K + 2) * (k + 1) := by positivity
    have : (0 : ℤ) ≤ k := by positivity
    linarith

/-- The `k`-th domino. -/
def cell (i₀ : ι) (K k : ℕ) : Set (ι → ℤ) := {dent i₀ K k, dent i₀ K k + step i₀ k}

/-- The domino cells are the union of the dominoes. -/
theorem mem_dents_iff {x : ι → ℤ} {n : ℕ} : x ∈ dents i₀ K n ↔ ∃ k < n, x ∈ cell i₀ K k := by
  simp [dents, cell]

/-- Different dominoes are disjoint. -/
theorem eq_of_mem_cell {x : ι → ℤ} {k k' : ℕ} (hk : k < K) (hk' : k' < K)
    (h : x ∈ cell i₀ K k) (h' : x ∈ cell i₀ K k') : k = k' := by
  have hkK : (k : ℤ) + 1 ≤ K := by exact_mod_cast hk
  have hkK' : (k' : ℤ) + 1 ≤ K := by exact_mod_cast hk'
  have val : ∀ j : ℕ, x ∈ cell i₀ K j → ∃ e : ℤ, 0 ≤ e ∧ e ≤ j + 1 ∧
      x i₀ = 2 + (2 * K + 2) * (j + 1) + e := by
    intro j hj
    rcases hj with rfl | rfl
    · exact ⟨0, le_rfl, by positivity, by rw [dent_apply_self]; ring⟩
    · refine ⟨j + 1, by positivity, le_rfl, ?_⟩
      simp [dent_apply_self, step]
  obtain ⟨e, e0, e1, he⟩ := val k h
  obtain ⟨e', e0', e1', he'⟩ := val k' h'
  rw [he] at he'
  rcases lt_trichotomy (k : ℤ) k' with hlt | heq | hgt
  · nlinarith
  · exact_mod_cast heq
  · nlinarith

omit [DecidableEq ι] in
/-- A box point moved by `N • v` with `v ≠ 0` leaves the box. -/
theorem smul_add_notMem_box {N : ℤ} {v d : ι → ℤ} (hv : v ≠ 0) (hd : d ∈ box N) :
    N • v + d ∉ box N := by
  intro h
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra hc; push Not at hc; exact hv (funext hc)
  obtain ⟨h1, h2⟩ := h i
  obtain ⟨d1, d2⟩ := hd i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
  rcases lt_or_gt_of_ne hi with hl | hl
  · nlinarith
  · nlinarith

/-- **Decomposition of a jigsaw tile.** Every point of `tile i₀ K w n` is `N • u + r` with `r` in
the box, where either `u = 0` and `r` is not a domino cell, or `u = w k` and `r` lies in the
`k`-th domino for some `k < n`. -/
theorem decomp {n : ℕ} (hn : n ≤ K) {τ : ι → ℤ} (hτ : τ ∈ tile i₀ K w n) :
    ∃ u r, r ∈ box (side K) ∧ τ = side K • u + r ∧
      ((u = 0 ∧ r ∉ dents i₀ K n) ∨ ∃ k < n, u = w k ∧ r ∈ cell i₀ K k) := by
  rcases mem_tile.mp hτ with ⟨hb, hd⟩ | ⟨k, hk, h | h⟩
  · exact ⟨0, τ, hb, by simp, Or.inl ⟨rfl, hd⟩⟩
  · refine ⟨w k, dent i₀ K k, dents_subset_box (i₀ := i₀) hn (mem_dents_iff.mpr ⟨k, hk, ?_⟩), h,
      Or.inr ⟨k, hk, rfl, ?_⟩⟩ <;> simp [cell]
  · refine ⟨w k, dent i₀ K k + step i₀ k,
      dents_subset_box (i₀ := i₀) hn (mem_dents_iff.mpr ⟨k, hk, ?_⟩), h,
      Or.inr ⟨k, hk, rfl, ?_⟩⟩ <;>
      simp [cell]

/-- The origin lies in every jigsaw tile. -/
theorem zero_mem_tile (n : ℕ) : (0 : ι → ℤ) ∈ tile i₀ K w n := by
  refine mem_tile.mpr (Or.inl ⟨fun i => ⟨le_rfl, side_pos K⟩, fun h => ?_⟩)
  have := two_le_of_mem_dents h
  simp at this

/-- A moved domino cell of the `k`-th domino lies in the tile with `n > k` features. -/
theorem smul_add_mem_tile {n k : ℕ} (hk : k < n) {r : ι → ℤ} (hr : r ∈ cell i₀ K k) :
    side K • w k + r ∈ tile i₀ K w n := by
  rcases hr with rfl | rfl
  · exact mem_tile.mpr (Or.inr ⟨k, hk, Or.inl rfl⟩)
  · exact mem_tile.mpr (Or.inr ⟨k, hk, Or.inr rfl⟩)

/-- A box point that is not a domino cell lies in the tile. -/
theorem mem_tile_of_mem_box {n : ℕ} {r : ι → ℤ} (hr : r ∈ box (side K))
    (hd : r ∉ dents i₀ K n) : r ∈ tile i₀ K w n :=
  mem_tile.mpr (Or.inl ⟨hr, hd⟩)

/-- The first cell of a present domino is not in the tile. -/
theorem dent_notMem_tile {n k : ℕ} (hn : n ≤ K) (hk : k < n) (hw : ∀ k < K, w k ≠ 0) :
    dent i₀ K k ∉ tile i₀ K w n := by
  have hd : dent i₀ K k ∈ dents i₀ K n := mem_dents_iff.mpr ⟨k, hk, by simp [cell]⟩
  intro h
  obtain ⟨u, r, hr, he, hc⟩ := decomp hn h
  rcases hc with ⟨rfl, hr'⟩ | ⟨k', hk', rfl, hc⟩
  · simp only [smul_zero, zero_add] at he; exact hr' (he ▸ hd)
  · exact smul_add_notMem_box (hw k' (lt_of_lt_of_le hk' hn)) hr
      (he ▸ dents_subset_box hn hd)

/-- A tile point divisible by `N` is the origin. -/
theorem eq_zero_of_mem_tile {n : ℕ} (hn : n ≤ K) {τ u : ι → ℤ} (hτ : τ ∈ tile i₀ K w n)
    (he : τ = side K • u) : τ = 0 := by
  obtain ⟨u', r, hr, he', hc⟩ := decomp hn hτ
  have h0 : (0 : ι → ℤ) ∈ box (side K) := fun i => ⟨le_rfl, side_pos K⟩
  obtain ⟨-, hr0⟩ := eq_of_smul_add_eq hr h0 (by rw [← he', add_zero, he])
  subst hr0
  rcases hc with ⟨rfl, -⟩ | ⟨k, hk, -, hc⟩
  · simpa using he'
  · have := two_le_of_mem_dents (n := n) (mem_dents_iff.mpr ⟨k, hk, hc⟩)
    simp at this

end MathlibExt.Combinatorics.PeriodicTiling.LatticeLib.Jigsaw
