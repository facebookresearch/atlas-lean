/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.CorruptedReadAssembly
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Dense read starts from the coverage number

With at least `m` times the coverage number of reads, where `m b ≥ 3 L`, every block of `b`
consecutive start positions contains a read start, except for a fraction of at most
`4 L² δ² / ((1 - δ)² b (n - L + 1))` of the start tuples.

The proof takes `⌊(n - L + 1) / L⌋` disjoint windows of `L` start positions, each of which must
meet the starts for its last position to be covered, bounds the number of start tuples leaving
some window empty from below by a second-moment estimate, and finishes with a union bound over
the blocks and `(1 - b / G)^m ≤ (1 - L / G)²` for `G = n - L + 1`. The bounds are derived here.
-/

-- The containing proof uses private declarations from this module through `import all`.
set_option linter.privateModule false

namespace Domains.Biology.ComputationalBiology.CorruptedReadAssembly

open Finset

-- Every run of `g` consecutive start positions in `Fin G` contains a start of `T`.
private def DenseStarts {G N : ℕ} (g : ℕ) (T : Fin N → Fin G) : Prop :=
  ∀ a : ℕ, a + g ≤ G → ∃ i, a ≤ (T i : ℕ) ∧ (T i : ℕ) < a + g

-- The number of start tuples avoiding a set `B` of starts.
private theorem card_filter_forall_notMem {G N : ℕ} (B : Finset (Fin G)) :
    (univ.filter fun T : Fin N → Fin G => ∀ i, T i ∉ B).card = (G - B.card) ^ N := by
  classical
  have he : (univ.filter fun T : Fin N → Fin G => ∀ i, T i ∉ B) =
      Fintype.piFinset fun _ : Fin N => Bᶜ := by
    ext T
    simp [Fintype.mem_piFinset]
  rw [he, Fintype.card_piFinset_const, card_compl, Fintype.card_fin]

-- Second moment: with `k` pairwise disjoint windows of `L` starts each, the number of start
-- tuples leaving some window empty is large.
private theorem sq_le_card_exists_forall_notMem_mul {G N k L : ℕ} (W : Fin k → Finset (Fin G))
    (hW : ∀ j, (W j).card = L) (hd : ∀ j j', j ≠ j' → Disjoint (W j) (W j')) :
    (k * (G - L) ^ N) ^ 2 ≤
      (univ.filter fun T : Fin N → Fin G => ∃ j, ∀ i, T i ∉ W j).card *
        (k * (G - L) ^ N + k * (k - 1) * (G - 2 * L) ^ N) := by
  classical
  let a : Fin k → (Fin N → Fin G) → ℕ := fun j T => if ∀ i, T i ∉ W j then 1 else 0
  let Z : (Fin N → Fin G) → ℕ := fun T => ∑ j, a j T
  let S := univ.filter fun T : Fin N → Fin G => ∃ j, ∀ i, T i ∉ W j
  have hcount (j : Fin k) : ∑ T, a j T = (G - L) ^ N := by
    simp only [a, sum_boole, Nat.cast_id]
    rw [card_filter_forall_notMem, hW]
  have hpair (j j' : Fin k) : ∑ T, a j T * a j' T =
      if j = j' then (G - L) ^ N else (G - 2 * L) ^ N := by
    by_cases hjj : j = j'
    · subst hjj
      simp only [↓reduceIte]
      rw [← hcount j]
      refine sum_congr rfl fun T _ => ?_
      simp only [a]
      split_ifs <;> simp
    · simp only [hjj, ↓reduceIte]
      have : ∀ T, a j T * a j' T = if ∀ i, T i ∉ W j ∪ W j' then 1 else 0 := by
        intro T
        simp only [a, Finset.mem_union, not_or, forall_and]
        split_ifs <;> simp_all
      simp only [this, sum_boole, Nat.cast_id]
      rw [card_filter_forall_notMem, card_union_of_disjoint (hd j j' hjj), hW, hW, two_mul]
  have hZ1 : ∑ T, Z T = k * (G - L) ^ N := by
    simp only [Z]
    rw [sum_comm]
    simp [hcount]
  have hrow (j : Fin k) : ∑ j', (if j = j' then (G - L) ^ N else (G - 2 * L) ^ N) =
      (G - L) ^ N + (k - 1) * (G - 2 * L) ^ N := by
    rw [sum_ite, filter_eq, filter_ne]
    simp [card_erase_of_mem]
  have hZ2 : ∑ T, Z T ^ 2 = k * (G - L) ^ N + k * (k - 1) * (G - 2 * L) ^ N := by
    simp only [Z, sq, sum_mul_sum]
    rw [sum_comm]
    have : ∀ j : Fin k, ∑ T : Fin N → Fin G, ∑ j', a j T * a j' T =
        (G - L) ^ N + (k - 1) * (G - 2 * L) ^ N := by
      intro j
      rw [sum_comm]
      simp only [hpair, hrow]
    simp only [this, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hoff : ∀ T ∈ univ, T ∉ S → Z T = 0 := by
    intro T _ hT
    simp only [S, mem_filter, mem_univ, true_and, not_exists] at hT
    simp only [Z, a]
    refine sum_eq_zero fun j _ => ?_
    simp only [hT j, ↓reduceIte]
  have hsumS : ∑ T, Z T = ∑ T ∈ S, Z T :=
    (sum_subset (subset_univ S) hoff).symm
  have hcs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℕ)) Z
  simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one] at hcs
  calc (k * (G - L) ^ N) ^ 2 = (∑ T ∈ S, Z T) ^ 2 := by rw [← hsumS, hZ1]
    _ ≤ S.card * ∑ T ∈ S, Z T ^ 2 := hcs
    _ ≤ S.card * ∑ T, Z T ^ 2 :=
        Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ S))
    _ = _ := by rw [hZ2]

-- The real-valued consequence of the second moment: a start-tuple count of at most `δ G^N`
-- leaving some window empty forces `k (G - L)^N (1 - δ) ≤ δ G^N`.
private theorem mul_pow_mul_one_sub_le {G N k L : ℕ} (W : Fin k → Finset (Fin G))
    (hW : ∀ j, (W j).card = L) (hd : ∀ j j', j ≠ j' → Disjoint (W j) (W j'))
    (hLG : 2 * L ≤ G) {δ : ℝ}
    (h : ((univ.filter fun T : Fin N → Fin G => ∃ j, ∀ i, T i ∉ W j).card : ℝ) ≤
      δ * (G : ℝ) ^ N) :
    (k : ℝ) * ((G : ℝ) - L) ^ N * (1 - δ) ≤ δ * (G : ℝ) ^ N := by
  have hsm := sq_le_card_exists_forall_notMem_mul (N := N) W hW hd
  set S := ((univ.filter fun T : Fin N → Fin G => ∃ j, ∀ i, T i ∉ W j).card : ℝ) with hS
  have hL1 : ((G - L : ℕ) : ℝ) = (G : ℝ) - L := by
    rw [Nat.cast_sub (by omega)]
  have hL2 : ((G - 2 * L : ℕ) : ℝ) = (G : ℝ) - 2 * L := by
    rw [Nat.cast_sub hLG]; push_cast; ring
  set A : ℝ := (k : ℝ) * ((G : ℝ) - L) ^ N with hA
  set B : ℝ := (k : ℝ) * ((k : ℝ) - 1) * ((G : ℝ) - 2 * L) ^ N with hB
  have hGL : (0 : ℝ) ≤ (G : ℝ) - 2 * L := by
    have : (2 * L : ℝ) ≤ G := by exact_mod_cast hLG
    linarith
  have hsmR : A ^ 2 ≤ S * (A + B) := by
    have := (Nat.cast_le (α := ℝ)).2 hsm
    push_cast at this
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp [A, B]
    · have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk]; simp
      rw [hL1, hL2, hk1] at this
      simpa [A, B] using this
  have hS0 : 0 ≤ S := Nat.cast_nonneg _
  have hA0 : 0 ≤ A := by
    have : (0 : ℝ) ≤ (G : ℝ) - L := by linarith
    positivity
  -- `B G^N ≤ A²`
  have hBA : B * (G : ℝ) ^ N ≤ A ^ 2 := by
    have hk : (k : ℝ) * ((k : ℝ) - 1) ≤ (k : ℝ) ^ 2 := by
      nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    have hbase : ((G : ℝ) - 2 * L) * G ≤ ((G : ℝ) - L) ^ 2 := by nlinarith
    have hbaseN : (((G : ℝ) - 2 * L) * G) ^ N ≤ (((G : ℝ) - L) ^ 2) ^ N :=
      pow_le_pow_left₀ (by have : (0:ℝ) ≤ G := Nat.cast_nonneg G; positivity) hbase N
    rw [mul_pow, ← pow_mul, mul_comm 2 N, pow_mul] at hbaseN
    -- `hbaseN : (G - 2L)^N * G^N ≤ ((G - L)^N)^2`
    have hpow0 : (0 : ℝ) ≤ ((G : ℝ) - 2 * L) ^ N * (G : ℝ) ^ N := by
      have : (0:ℝ) ≤ G := Nat.cast_nonneg G
      positivity
    calc B * (G : ℝ) ^ N = (k : ℝ) * ((k : ℝ) - 1) * (((G : ℝ) - 2 * L) ^ N * (G : ℝ) ^ N) := by
          simp only [B]; ring
      _ ≤ (k : ℝ) ^ 2 * (((G : ℝ) - L) ^ N) ^ 2 := by
          rcases Nat.eq_zero_or_pos k with hk0 | hk0
          · subst hk0; simp
          · have hk1 : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by
              have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
              nlinarith
            calc (k : ℝ) * ((k : ℝ) - 1) * (((G : ℝ) - 2 * L) ^ N * (G : ℝ) ^ N)
                ≤ (k : ℝ) * ((k : ℝ) - 1) * ((((G : ℝ) - L) ^ N) ^ 2) := by
                  exact mul_le_mul_of_nonneg_left hbaseN hk1
              _ ≤ (k : ℝ) ^ 2 * (((G : ℝ) - L) ^ N) ^ 2 :=
                  mul_le_mul_of_nonneg_right hk (sq_nonneg _)
      _ = A ^ 2 := by simp only [A]; ring
  have hδ0 : 0 ≤ δ * (G : ℝ) ^ N := le_trans hS0 h
  have hB0 : 0 ≤ B := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0; simp [B]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      have : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
      positivity
  -- combine: A² ≤ δ G^N (A + B) ≤ δ G^N A + δ A²
  have h2 : A ^ 2 ≤ δ * (G : ℝ) ^ N * A + δ * A ^ 2 := by
    have e1 : A ^ 2 ≤ δ * (G : ℝ) ^ N * (A + B) :=
      le_trans hsmR (mul_le_mul_of_nonneg_right h (by positivity))
    rcases le_or_gt 0 δ with hδ | hδ
    · nlinarith
    · -- δ < 0 forces `G^N = 0`, so `S = 0` and the claim is immediate
      have hG0 : (G : ℝ) ^ N = 0 := by
        have : δ * (G : ℝ) ^ N ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hδ.le (by positivity)
        have h0 : δ * (G : ℝ) ^ N = 0 := le_antisymm this hδ0
        rcases mul_eq_zero.mp h0 with h' | h'
        · exact absurd h' hδ.ne
        · exact h'
      have : A ^ 2 ≤ 0 := by
        have := le_trans hsmR (mul_le_mul_of_nonneg_right h (by positivity))
        simpa [hG0] using this
      nlinarith [sq_nonneg A]
  -- divide by `A`
  rcases eq_or_lt_of_le hA0 with hA | hA
  · rw [← hA]; simpa using hδ0
  · have : A * (A * (1 - δ)) ≤ A * (δ * (G : ℝ) ^ N) := by nlinarith
    exact le_of_mul_le_mul_left this hA

-- `(1 - x)^m ≤ (1 - y)^2` when `m x ≥ 3 y` and `y ≤ 1/5`.
private theorem one_sub_pow_le_one_sub_sq {x y : ℝ} {m : ℕ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy : y ≤ 1 / 5) (hmxy : 3 * y ≤ m * x) :
    (1 - x) ^ m ≤ (1 - y) ^ 2 := by
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ x by linarith) m
  have hprod : (1 - x) ^ m * (1 + x) ^ m ≤ 1 := by
    rw [← mul_pow]
    apply pow_le_one₀ <;> nlinarith
  have h1x : 0 ≤ (1 - x) ^ m := pow_nonneg (by linarith) m
  have key : (1 - x) ^ m * (1 + m * x) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left hb h1x) hprod
  have hpoly : 1 ≤ (1 + 3 * y) * (1 - y) ^ 2 := by
    have h5 : 0 ≤ 1 - 5 * y := by linarith
    have e1 := mul_nonneg hy0 h5
    have e2 := mul_nonneg hy0 (mul_nonneg hy0 hy0)
    nlinarith
  calc (1 - x) ^ m ≤ (1 - x) ^ m * ((1 + 3 * y) * (1 - y) ^ 2) :=
        le_mul_of_one_le_right h1x hpoly
    _ ≤ (1 - x) ^ m * ((1 + m * x) * (1 - y) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ h1x
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = ((1 - x) ^ m * (1 + m * x)) * (1 - y) ^ 2 := by ring
    _ ≤ 1 * (1 - y) ^ 2 := mul_le_mul_of_nonneg_right key (sq_nonneg _)
    _ = (1 - y) ^ 2 := one_mul _

-- The starts in `[a, b)` as a finset of `Fin G`, for `b ≤ G`, have `b - a` elements.
private theorem card_filter_val_mem_Ico {G a b : ℕ} (h : b ≤ G) :
    (univ.filter fun t : Fin G => a ≤ (t : ℕ) ∧ (t : ℕ) < b).card = b - a := by
  rw [← Nat.card_Ico, ← card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ht
  · intro hx
    exact ⟨⟨x, by omega⟩, hx, rfl⟩

-- The window of the `j`-th block of `b` consecutive starts.
private def blockStarts (G b : ℕ) (j : ℕ) : Finset (Fin G) :=
  univ.filter fun t : Fin G => j * b ≤ (t : ℕ) ∧ (t : ℕ) < j * b + b

private theorem card_blockStarts {G b j : ℕ} (h : j * b + b ≤ G) :
    (blockStarts G b j).card = b := by
  rw [blockStarts, card_filter_val_mem_Ico h]
  omega

private theorem disjoint_blockStarts {G b j j' : ℕ} (hjj : j ≠ j') :
    Disjoint (blockStarts G b j) (blockStarts G b j') := by
  rw [Finset.disjoint_left]
  intro t ht ht'
  simp only [blockStarts, mem_filter, mem_univ, true_and] at ht ht'
  have e1 : (t : ℕ) / b = j :=
    Nat.div_eq_of_lt_le ht.1 (by rw [Nat.add_mul, one_mul]; exact ht.2)
  have e2 : (t : ℕ) / b = j' :=
    Nat.div_eq_of_lt_le ht'.1 (by rw [Nat.add_mul, one_mul]; exact ht'.2)
  exact hjj (e1.symm.trans e2)

-- A coverage window left empty leaves its last position uncovered.
private theorem not_covers_of_forall_notMem_blockStarts {n L N : ℕ} (hL : 1 ≤ L) (hLn : L ≤ n)
    {T : Fin N → Fin (n - L + 1)} {j : ℕ} (hj : j * L + L ≤ n - L + 1)
    (h : ∀ i, T i ∉ blockStarts (n - L + 1) L j) : ¬ Covers L T := by
  intro hc
  obtain ⟨i, hi1, hi2⟩ := hc ⟨j * L + L - 1, by omega⟩
  apply h i
  simp only [blockStarts, mem_filter, mem_univ, true_and]
  simp only at hi1 hi2
  constructor <;> omega

-- The number of start tuples that fail to cover is at most `δ G^N`.
private theorem card_filter_not_covers_le {n L N : ℕ} {δ : ℝ}
    (hcov : 1 - δ ≤ coverProb n L N) :
    ((univ.filter fun T : Fin N → Fin (n - L + 1) => ¬ Covers L T).card : ℝ) ≤
      δ * ((n - L + 1 : ℕ) : ℝ) ^ N := by
  have hG : (0 : ℝ) < ((n - L + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  have htot := card_filter_add_card_filter_not
    (s := (univ : Finset (Fin N → Fin (n - L + 1)))) (fun T => Covers L T)
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at htot
  unfold coverProb Cslib.Bioinformatics.Assembly.LanderWaterman.normalizedCount at hcov
  rw [le_div_iff₀ (by positivity)] at hcov
  have h' : ((univ.filter fun T : Fin N → Fin (n - L + 1) => Covers L T).card : ℝ) +
      ((univ.filter fun T : Fin N → Fin (n - L + 1) => ¬ Covers L T).card : ℝ) =
      ((n - L + 1 : ℕ) : ℝ) ^ N := by exact_mod_cast htot
  nlinarith

-- The coverage windows: `k (G - L)^N (1 - δ) ≤ δ G^N` for `k = ⌊G / L⌋`.
private theorem coverage_window_bound {n L N : ℕ} {δ : ℝ} (hL : 1 ≤ L) (hLn : L ≤ n)
    (h2 : 2 * L ≤ n - L + 1) (hcov : 1 - δ ≤ coverProb n L N) :
    (((n - L + 1) / L : ℕ) : ℝ) * (((n - L + 1 : ℕ) : ℝ) - L) ^ N * (1 - δ) ≤
      δ * ((n - L + 1 : ℕ) : ℝ) ^ N := by
  have hkL : (n - L + 1) / L * L ≤ n - L + 1 := Nat.div_mul_le_self _ _
  have hjk : ∀ j : Fin ((n - L + 1) / L), (j : ℕ) * L + L ≤ n - L + 1 := by
    intro j
    have h1 := Nat.mul_le_mul_right L (Nat.succ_le_of_lt j.isLt)
    rw [Nat.succ_mul] at h1
    omega
  refine mul_pow_mul_one_sub_le (fun j : Fin ((n - L + 1) / L) => blockStarts (n - L + 1) L j)
    (fun j => card_blockStarts (hjk j))
    (fun j j' hjj => disjoint_blockStarts (fun h => hjj (Fin.ext h))) h2 ?_
  refine le_trans ?_ (card_filter_not_covers_le hcov)
  exact_mod_cast card_le_card fun T hT => by
    simp only [mem_filter, mem_univ, true_and] at hT ⊢
    obtain ⟨j, hj⟩ := hT
    exact not_covers_of_forall_notMem_blockStarts hL hLn (hjk j) hj

-- Union bound over the blocks.
private theorem card_filter_exists_forall_notMem_le {G N M b : ℕ} (B : ℕ → Finset (Fin G))
    (hB : ∀ j < M, (B j).card = b) :
    (univ.filter fun T : Fin N → Fin G => ∃ j < M, ∀ i, T i ∉ B j).card ≤
      M * (G - b) ^ N := by
  classical
  calc (univ.filter fun T : Fin N → Fin G => ∃ j < M, ∀ i, T i ∉ B j).card
      ≤ ((range M).biUnion fun j =>
          univ.filter fun T : Fin N → Fin G => ∀ i, T i ∉ B j).card := by
        apply card_le_card
        intro T hT
        simp only [mem_filter, mem_univ, true_and] at hT
        obtain ⟨j, hj, hT⟩ := hT
        simp only [mem_biUnion, mem_range, mem_filter, mem_univ, true_and]
        exact ⟨j, hj, hT⟩
    _ ≤ ∑ j ∈ range M, (univ.filter fun T : Fin N → Fin G => ∀ i, T i ∉ B j).card :=
        card_biUnion_le
    _ = ∑ j ∈ range M, (G - b) ^ N := by
        refine sum_congr rfl fun j hj => ?_
        rw [card_filter_forall_notMem, hB j (mem_range.mp hj)]
    _ = M * (G - b) ^ N := by simp

-- A missing run of `2 b - 1` starts contains a whole empty block.
private theorem exists_forall_notMem_blockStarts_of_not_denseStarts {G N b : ℕ} (hb : 1 ≤ b)
    {T : Fin N → Fin G} (h : ¬ DenseStarts (2 * b - 1) T) :
    ∃ j < G / b, ∀ i, T i ∉ blockStarts G b j := by
  simp only [DenseStarts, not_forall, not_exists, not_and, not_lt] at h
  obtain ⟨a, ha, hno⟩ := h
  have h1 := Nat.div_mul_le_self (a + b - 1) b
  have h2 := Nat.lt_div_mul_add (a := a + b - 1) (b := b) (by omega)
  refine ⟨(a + b - 1) / b, ?_, ?_⟩
  · have : ((a + b - 1) / b + 1) * b ≤ G := by rw [Nat.add_mul, one_mul]; omega
    have := (Nat.le_div_iff_mul_le (by omega)).2 this
    omega
  · intro i hi
    simp only [blockStarts, mem_filter, mem_univ, true_and] at hi
    have := hno i (by omega)
    omega

-- **Dense starts.** With `N' ≥ m N` reads, `m b ≥ 3 L` and `1 - δ ≤ coverProb n L N`, the
-- fraction of start tuples with an empty block of `b` starts is at most
-- `4 L² δ² / ((1 - δ)² b G)`.
private theorem card_exists_empty_block_div_le {n L N N' b m : ℕ} {δ : ℝ}
    (hL : 1 ≤ L) (hLn : L ≤ n) (h5 : 5 * L ≤ n - L + 1) (hb : 1 ≤ b) (hbG : b ≤ n - L + 1)
    (hmb : 3 * L ≤ m * b) (hN' : m * N ≤ N') (hδ1 : δ < 1)
    (hcov : 1 - δ ≤ coverProb n L N) :
    ((univ.filter fun T : Fin N' → Fin (n - L + 1) => ∃ j < (n - L + 1) / b,
        ∀ i, T i ∉ blockStarts (n - L + 1) b j).card : ℝ) / ((n - L + 1 : ℕ) : ℝ) ^ N' ≤
      4 * (L : ℝ) ^ 2 * δ ^ 2 / ((1 - δ) ^ 2 * b * ((n - L + 1 : ℕ) : ℝ)) := by
  have hwin := coverage_window_bound hL hLn (by omega) hcov
  set G := n - L + 1 with hGdef
  set M := G / b with hMdef
  set k := G / L with hkdef
  have hG0 : (0 : ℝ) < (G : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hGN' : (0 : ℝ) < (G : ℝ) ^ N' := pow_pos hG0 _
  have hGN : (0 : ℝ) < (G : ℝ) ^ N := pow_pos hG0 _
  -- union bound
  have hunion := card_filter_exists_forall_notMem_le (N := N') (M := M) (b := b)
    (blockStarts G b) (fun j hj => card_blockStarts (by
      have h1 := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hj)
      rw [Nat.succ_mul] at h1
      have h2 : M * b ≤ G := Nat.div_mul_le_self G b
      omega))
  have hbR : (b : ℝ) ≤ G := by exact_mod_cast hbG
  have hLR : (5 * L : ℝ) ≤ G := by exact_mod_cast h5
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  set x : ℝ := (b : ℝ) / G with hx
  set y : ℝ := (L : ℝ) / G with hy
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one hG0]; exact hbR
  have hy0 : 0 ≤ y := by positivity
  have hy5 : y ≤ 1 / 5 := by rw [hy, div_le_iff₀ hG0]; linarith
  have hmxy : 3 * y ≤ (m : ℝ) * x := by
    rw [hx, hy, mul_div_assoc', ← mul_div_assoc, div_le_div_iff_of_pos_right hG0]
    exact_mod_cast hmb
  have hpow := one_sub_pow_le_one_sub_sq hx0 hx1 hy0 hy5 hmxy
  -- `(G - b)^N' / G^N' = (1 - x)^N'`
  have hGb : ((G - b : ℕ) : ℝ) = (G : ℝ) - b := by rw [Nat.cast_sub hbG]
  have e1 : (((G - b : ℕ) : ℝ) ^ N') / (G : ℝ) ^ N' = (1 - x) ^ N' := by
    rw [hGb, ← div_pow]; congr 1; rw [hx]; field_simp
  set u : ℝ := (1 - y) ^ N with hu
  have hu0 : 0 ≤ u := pow_nonneg (by linarith) _
  have hstep : (1 - x) ^ N' ≤ u ^ 2 := by
    calc (1 - x) ^ N' ≤ (1 - x) ^ (m * N) :=
          pow_le_pow_of_le_one (by linarith) (by linarith) hN'
      _ = ((1 - x) ^ m) ^ N := by rw [pow_mul]
      _ ≤ ((1 - y) ^ 2) ^ N := pow_le_pow_left₀ (pow_nonneg (by linarith) _) hpow N
      _ = u ^ 2 := by rw [hu, ← pow_mul, ← pow_mul, mul_comm]
  -- the coverage windows give `k u (1 - δ) ≤ δ`
  have hku : (k : ℝ) * u * (1 - δ) ≤ δ := by
    have e2 : ((G : ℝ) - L) ^ N = u * (G : ℝ) ^ N := by
      rw [hu, ← mul_pow]; congr 1; rw [hy]; field_simp
    rw [e2] at hwin
    have : ((k : ℝ) * u * (1 - δ)) * (G : ℝ) ^ N ≤ δ * (G : ℝ) ^ N := by
      calc ((k : ℝ) * u * (1 - δ)) * (G : ℝ) ^ N = (k : ℝ) * (u * (G : ℝ) ^ N) * (1 - δ) := by
            ring
        _ ≤ δ * (G : ℝ) ^ N := hwin
    exact le_of_mul_le_mul_right this hGN
  -- `G ≤ 2 k L` and `M b ≤ G`
  have hkL : G ≤ 2 * (k * L) := by
    have h1 : G < k * L + L := by rw [hkdef]; exact Nat.lt_div_mul_add (by omega)
    omega
  have hkLR : (G : ℝ) ≤ 2 * k * L := by
    have : ((G : ℕ) : ℝ) ≤ ((2 * (k * L) : ℕ) : ℝ) := by exact_mod_cast hkL
    push_cast at this; linarith
  have hMb : ((M : ℕ) : ℝ) * b ≤ G := by exact_mod_cast Nat.div_mul_le_self G b
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h1δ : 0 < 1 - δ := by linarith
  -- assemble
  calc ((univ.filter fun T : Fin N' → Fin G => ∃ j < M,
          ∀ i, T i ∉ blockStarts G b j).card : ℝ) / (G : ℝ) ^ N'
      ≤ ((M * (G - b) ^ N' : ℕ) : ℝ) / (G : ℝ) ^ N' := by
        apply div_le_div_of_nonneg_right _ hGN'.le
        exact_mod_cast hunion
    _ = M * (1 - x) ^ N' := by
        rw [← e1]; push_cast; ring
    _ ≤ M * u ^ 2 := mul_le_mul_of_nonneg_left hstep hM0
    _ ≤ 4 * (L : ℝ) ^ 2 * δ ^ 2 / ((1 - δ) ^ 2 * b * (G : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have hkuδ : 0 ≤ (k : ℝ) * u * (1 - δ) := by positivity
        have hsq : ((k : ℝ) * u * (1 - δ)) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hkuδ hku 2
        have hG2 : (G : ℝ) ^ 2 ≤ (2 * k * L) ^ 2 := pow_le_pow_left₀ hG0.le hkLR 2
        have hu2 : 0 ≤ u ^ 2 * (1 - δ) ^ 2 := by positivity
        calc (M : ℝ) * u ^ 2 * ((1 - δ) ^ 2 * b * G)
            = ((M : ℝ) * b) * G * (u ^ 2 * (1 - δ) ^ 2) := by ring
          _ ≤ (G : ℝ) * G * (u ^ 2 * (1 - δ) ^ 2) := by
              apply mul_le_mul_of_nonneg_right _ hu2
              exact mul_le_mul_of_nonneg_right hMb hG0.le
          _ = (G : ℝ) ^ 2 * (u ^ 2 * (1 - δ) ^ 2) := by ring
          _ ≤ (2 * k * L) ^ 2 * (u ^ 2 * (1 - δ) ^ 2) :=
              mul_le_mul_of_nonneg_right hG2 hu2
          _ = 4 * (L : ℝ) ^ 2 * ((k : ℝ) * u * (1 - δ)) ^ 2 := by ring
          _ ≤ 4 * (L : ℝ) ^ 2 * δ ^ 2 := by
              apply mul_le_mul_of_nonneg_left hsq; positivity

end Domains.Biology.ComputationalBiology.CorruptedReadAssembly
