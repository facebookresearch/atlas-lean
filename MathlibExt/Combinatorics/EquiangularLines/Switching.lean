/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.EquiangularLines.Basic
import MathlibExt.Combinatorics.SimpleGraph.RamseyErdosLowerBound
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Switching an equiangular family to bounded degree

For $0 < \alpha < 1$ there is $\Delta$ such that every finite family of unit vectors with pairwise
inner products $\pm\alpha$ can be re-signed (each vector replaced by itself or its negative) so
that each vector has inner product $-\alpha$ with at most $\Delta$ others.

Source: Z. Jiang, J. Tidor, Y. Yao, S. Zhang, and Y. Zhao, *Equiangular lines with a fixed
angle*, Ann. of Math. (2) 194 (2021), 729–743, Theorem 2.1 and Section 5 (after I. Balla,
F. Dräxler, P. Keevash, and B. Sudakov, *Equiangular lines and spherical codes in Euclidean
space*, Invent. Math. 211 (2018), 179–212, Lemmas 2.7 and 2.8).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.EquiangularLines

open Finset

section Switching

variable {d N : ℕ} {α : ℝ} {w : Fin N → EuclideanSpace ℝ (Fin d)}

/-- The adjacency quadratic sum $\sum_{i \sim j} c_i c_j$ of `negGraph w α`. -/
private noncomputable def adjSum (w : Fin N → EuclideanSpace ℝ (Fin d)) (α : ℝ)
    (c : Fin N → ℝ) : ℝ :=
  ∑ i, ∑ j, if (negGraph w α).Adj i j then c i * c j else 0

private lemma inner_eq_ite (hα : 0 < α) (hw : ∀ i, ‖w i‖ = 1)
    (hwα : ∀ i j, i ≠ j → |inner ℝ (w i) (w j)| = α) (i j : Fin N) :
    inner ℝ (w i) (w j) = α + (if i = j then 1 - α else 0) -
      (if (negGraph w α).Adj i j then 2 * α else 0) := by
  split_ifs with hij hadj hadj
  · exact absurd hadj fun h => h.1 hij
  · subst hij
    rw [real_inner_self_eq_norm_sq, hw]
    ring
  · rw [hadj.2]
    ring
  · rcases (abs_eq hα.le).1 (hwα i j hij) with h | h
    · rw [h]
      ring
    · exact absurd ⟨hij, h⟩ hadj

/-- Positive semidefiniteness of the Gram matrix, as an inequality on `adjSum`. -/
private lemma two_mul_adjSum_le (hα : 0 < α) (hw : ∀ i, ‖w i‖ = 1)
    (hwα : ∀ i j, i ≠ j → |inner ℝ (w i) (w j)| = α) (c : Fin N → ℝ) :
    2 * α * adjSum w α c ≤ (1 - α) * ∑ i, c i ^ 2 + α * (∑ i, c i) ^ 2 := by
  have h0 : 0 ≤ ‖∑ i, c i • w i‖ ^ 2 := by positivity
  have h1 : ‖∑ i, c i • w i‖ ^ 2 = ∑ i, ∑ j, c i * c j * inner ℝ (w i) (w j) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have e : ∀ i j, c i * c j * inner ℝ (w i) (w j) = α * (c i * c j) +
      (1 - α) * (if i = j then c i * c j else 0) -
      2 * α * (if (negGraph w α).Adj i j then c i * c j else 0) := by
    intro i j
    rw [inner_eq_ite hα hw hwα]
    split_ifs <;> ring
  have h2 : ∑ i, ∑ j, c i * c j * inner ℝ (w i) (w j) =
      α * (∑ i, c i) ^ 2 + (1 - α) * ∑ i, c i ^ 2 - 2 * α * adjSum w α c := by
    have hA : ∑ i, ∑ j, α * (c i * c j) = α * (∑ i, c i) ^ 2 := by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
    have hB : ∑ i, ∑ j, (1 - α) * (if i = j then c i * c j else 0) =
        (1 - α) * ∑ i, c i ^ 2 := by
      simp only [← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sq]
    have hC : ∑ i, ∑ j, 2 * α * (if (negGraph w α).Adj i j then c i * c j else 0) =
        2 * α * adjSum w α c := by
      simp only [adjSum, Finset.mul_sum]
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, hA, hB, hC]
  linarith

private lemma adjSum_le (hα : 0 < α) (hw : ∀ i, ‖w i‖ = 1)
    (hwα : ∀ i j, i ≠ j → |inner ℝ (w i) (w j)| = α) (c : Fin N → ℝ) (hc : ∑ i, c i = 0) :
    adjSum w α c ≤ (1 - α) / (2 * α) * ∑ i, c i ^ 2 := by
  have h := two_mul_adjSum_le hα hw hwα c
  rw [hc] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

private lemma le_adjSum (c : Fin N → ℝ)
    (hnn : ∀ i j, (negGraph w α).Adj i j → 0 ≤ c i * c j)
    (T : Finset (Fin N × Fin N)) (hT : ∀ p ∈ T, (negGraph w α).Adj p.1 p.2) :
    ∑ p ∈ T, c p.1 * c p.2 ≤ adjSum w α c := by
  rw [adjSum, ← Finset.sum_product', Finset.univ_product_univ]
  calc ∑ p ∈ T, c p.1 * c p.2
      = ∑ p ∈ T, (if (negGraph w α).Adj p.1 p.2 then c p.1 * c p.2 else 0) :=
        Finset.sum_congr rfl fun p hp => by simp [hT p hp]
    _ ≤ ∑ p : Fin N × Fin N,
          (if (negGraph w α).Adj p.1 p.2 then c p.1 * c p.2 else 0) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => ?_
        split_ifs with h
        · exact hnn _ _ h
        · exact le_rfl

/-- **Lemma 5.1.** A clique of `negGraph w α` has at most $1/\alpha + 1$ vertices. -/
private lemma clique_card_le (hα : 0 < α) (hw : ∀ i, ‖w i‖ = 1)
    (hwα : ∀ i j, i ≠ j → |inner ℝ (w i) (w j)| = α) (S : Finset (Fin N))
    (hS : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (negGraph w α).Adj i j) :
    α * ((S.card : ℝ) - 1) ≤ 1 := by
  let c : Fin N → ℝ := fun i => if i ∈ S then 1 else 0
  have hsum : ∑ i, c i = S.card := by simp [c]
  have hsq : ∑ i, c i ^ 2 = S.card := by simp [c]
  have hQ : (S.card : ℝ) * S.card - S.card ≤ adjSum w α c := by
    have h := le_adjSum (w := w) (α := α) c ?_ S.offDiag ?_
    · have hT : ∑ p ∈ S.offDiag, c p.1 * c p.2 = (S.offDiag.card : ℝ) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [mem_offDiag] at hp
        simp [c, hp.1, hp.2.1]
      have hcard : (S.offDiag.card : ℝ) = S.card * S.card - S.card := by
        rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
        push_cast
        ring
      linarith
    · intro i j _
      simp only [c]
      split_ifs <;> norm_num
    · intro p hp
      rw [mem_offDiag] at hp
      exact hS _ hp.1 _ hp.2.1 hp.2.2
  have h := two_mul_adjSum_le hα hw hwα c
  rw [hsum, hsq] at h
  have h2 := mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ 2 * α)
  have hm : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  rcases hm.lt_or_eq with hm | hm
  · have : (S.card : ℝ) * (α * (S.card - 1)) ≤ S.card * 1 := by nlinarith
    exact le_of_mul_le_mul_left this hm
  · rw [← hm]
    nlinarith

/-- **Lemma 5.3(a).** A vertex `u` outside `X` with no neighbour in `X`, adjacent to every
vertex of a set `L` of vertices outside `X` with no neighbour in `X`, forces
$|X| (|L| - \lambda^2) \le |L| (1 + \lambda)^2$. -/
private lemma star_bound (hα : α ∈ Set.Ioo 0 1) (hw : ∀ i, ‖w i‖ = 1)
    (hwα : ∀ i j, i ≠ j → |inner ℝ (w i) (w j)| = α) {lam : ℝ}
    (hlam : (1 - α) / (2 * α) = lam) (X L : Finset (Fin N)) (u : Fin N) (huX : u ∉ X)
    (huX' : ∀ x ∈ X, ¬ (negGraph w α).Adj u x) (hLX : ∀ l ∈ L, l ∉ X)
    (hLX' : ∀ l ∈ L, ∀ x ∈ X, ¬ (negGraph w α).Adj l x)
    (huL : ∀ l ∈ L, (negGraph w α).Adj u l) :
    (X.card : ℝ) * (L.card - lam ^ 2) ≤ L.card * (1 + lam) ^ 2 := by
  have hlam0 : 0 < lam := by
    rw [← hlam]
    have := hα.1
    have := hα.2
    apply div_pos <;> linarith
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = L.card := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = X.card := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := hk ▸ Nat.cast_nonneg _
  have hm0 : 0 ≤ m := hm ▸ Nat.cast_nonneg _
  have huL' : u ∉ L := fun h => (huL u h).1 rfl
  let c : Fin N → ℝ := fun i => (if i = u then k * m else 0) + (if i ∈ L then lam * m else 0) +
    (if i ∈ X then -(k * (1 + lam)) else 0)
  have hsum : ∑ i, c i = 0 := by
    simp only [c, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_mem,
      Finset.mem_univ, ite_true, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, ← hk, ← hm]
    ring
  have hc2 : ∀ i, c i ^ 2 = (if i = u then (k * m) ^ 2 else 0) +
      (if i ∈ L then (lam * m) ^ 2 else 0) + (if i ∈ X then (k * (1 + lam)) ^ 2 else 0) := by
    intro i
    by_cases h1 : i = u
    · subst h1
      simp [c, huL', huX]
    · by_cases h2 : i ∈ L
      · simp [c, h1, h2, hLX i h2]
      · by_cases h3 : i ∈ X
        · simp [c, h1, h2, h3]
        · simp [c, h1, h2, h3]
  have hsq : ∑ i, c i ^ 2 = (k * m) ^ 2 + k * (lam * m) ^ 2 + m * (k * (1 + lam)) ^ 2 := by
    simp only [hc2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_mem,
      Finset.mem_univ, ite_true, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, ← hk, ← hm]
  have hcu : c u = k * m := by simp [c, huL', huX]
  have hcl : ∀ l ∈ L, c l = lam * m := by
    intro l hl
    have hlu : l ≠ u := fun h => huL' (h ▸ hl)
    simp [c, hl, hlu, hLX l hl]
  have hcz : ∀ i, i ≠ u → i ∉ L → i ∉ X → c i = 0 := by
    intro i h1 h2 h3
    simp [c, h1, h2, h3]
  have hcpos : ∀ i, i ∉ X → 0 ≤ c i := by
    intro i hi
    simp only [c, hi, ite_false, add_zero]
    have : 0 ≤ k * m := mul_nonneg hk0 hm0
    have : 0 ≤ lam * m := mul_nonneg hlam0.le hm0
    split_ifs <;> linarith
  have hcX : ∀ i ∈ X, c i = -(k * (1 + lam)) := by
    intro i hi
    have h1 : i ≠ u := fun h => huX (h ▸ hi)
    have h2 : i ∉ L := fun h => hLX i h hi
    simp [c, h1, h2, hi]
  have hXzero : ∀ i j, (negGraph w α).Adj i j → i ∈ X → j ∉ X → c j = 0 := by
    intro i j hij hi hj
    refine hcz j ?_ ?_ hj
    · rintro rfl
      exact huX' i hi hij.symm
    · intro hj'
      exact hLX' j hj' i hi hij.symm
  have hnn : ∀ i j, (negGraph w α).Adj i j → 0 ≤ c i * c j := by
    intro i j hij
    by_cases hi : i ∈ X
    · by_cases hj : j ∈ X
      · rw [hcX i hi, hcX j hj]
        nlinarith
      · rw [hXzero i j hij hi hj, mul_zero]
    · by_cases hj : j ∈ X
      · rw [hXzero j i hij.symm hj hi, zero_mul]
      · exact mul_nonneg (hcpos i hi) (hcpos j hj)
  have hT : ∀ p ∈ ({u} ×ˢ L) ∪ (L ×ˢ {u}), (negGraph w α).Adj p.1 p.2 := by
    intro p hp
    rcases mem_union.1 hp with hp | hp
    · rw [mem_product, mem_singleton] at hp
      rw [hp.1]
      exact huL _ hp.2
    · rw [mem_product, mem_singleton] at hp
      rw [hp.2]
      exact (huL _ hp.1).symm
  have hTsum : ∑ p ∈ ({u} ×ˢ L) ∪ (L ×ˢ {u}), c p.1 * c p.2 =
      2 * k * (k * m * (lam * m)) := by
    rw [sum_union (disjoint_product.2 (Or.inl (disjoint_singleton_left.2 huL')))]
    have e1 : ∑ p ∈ {u} ×ˢ L, c p.1 * c p.2 = k * (k * m * (lam * m)) := by
      calc ∑ p ∈ {u} ×ˢ L, c p.1 * c p.2 = ∑ _p ∈ {u} ×ˢ L, k * m * (lam * m) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [mem_product, mem_singleton] at hp
            rw [hp.1, hcu, hcl _ hp.2]
        _ = _ := by rw [sum_const, card_product, card_singleton, one_mul, nsmul_eq_mul, hk]
    have e2 : ∑ p ∈ L ×ˢ {u}, c p.1 * c p.2 = k * (k * m * (lam * m)) := by
      calc ∑ p ∈ L ×ˢ {u}, c p.1 * c p.2 = ∑ _p ∈ L ×ˢ {u}, k * m * (lam * m) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [mem_product, mem_singleton] at hp
            rw [hp.2, hcu, hcl _ hp.1, mul_comm]
        _ = _ := by rw [sum_const, card_product, card_singleton, mul_one, nsmul_eq_mul, hk]
    rw [e1, e2]
    ring
  have h1 := le_adjSum c hnn _ hT
  have h2 := adjSum_le hα.1 hw hwα c hsum
  rw [hTsum] at h1
  rw [hlam, hsq] at h2
  rw [← hk, ← hm]
  rcases hk0.lt_or_eq with hk0 | hk0
  · rcases hm0.lt_or_eq with hm0 | hm0
    · have hpos : 0 < lam * k * m := by positivity
      have : lam * k * m * (2 * k * m) ≤
          lam * k * m * (k * m + lam ^ 2 * m + k * (1 + lam) ^ 2) := by
        nlinarith
      have := le_of_mul_le_mul_left this hpos
      nlinarith
    · rw [← hm0, zero_mul]
      positivity
  · rw [← hk0]
    nlinarith

/-- **Lemma 5.3(b).** Let `Y`, `Z` be disjoint with no edges between them, and let `C` be a set
of vertices outside `Y ∪ Z`, each adjacent to all of `Y` and to none of `Z`. If `Y` is nonempty,
then $|C| (|Z| - (1 + \lambda)^2) \le \lambda^2 |Z|$. -/
private lemma class_bound (hα : α ∈ Set.Ioo 0 1) (hw : ∀ i, ‖w i‖ = 1)
    (hwα : ∀ i j, i ≠ j → |inner ℝ (w i) (w j)| = α) {lam : ℝ}
    (hlam : (1 - α) / (2 * α) = lam) (Y Z C : Finset (Fin N)) (hYZ : ∀ y ∈ Y, y ∉ Z)
    (hYZ' : ∀ i ∈ Y, ∀ j ∈ Z, ¬ (negGraph w α).Adj i j) (hCY : ∀ x ∈ C, x ∉ Y)
    (hCZ : ∀ x ∈ C, x ∉ Z) (hadj : ∀ x ∈ C, ∀ y ∈ Y, (negGraph w α).Adj x y)
    (hnadj : ∀ x ∈ C, ∀ z ∈ Z, ¬ (negGraph w α).Adj x z) (hY : Y.Nonempty) :
    (C.card : ℝ) * (Z.card - (1 + lam) ^ 2) ≤ lam ^ 2 * Z.card := by
  have hlam0 : 0 < lam := by
    rw [← hlam]
    have := hα.1
    have := hα.2
    apply div_pos <;> linarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Y.card := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = Z.card := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = C.card := ⟨_, rfl⟩
  have ha1 : 1 ≤ a := by
    rw [ha]
    exact_mod_cast hY.card_pos
  have hb0 : 0 ≤ b := hb ▸ Nat.cast_nonneg _
  have he0 : 0 ≤ e := he ▸ Nat.cast_nonneg _
  let c : Fin N → ℝ := fun i => (if i ∈ Y then b * e else 0) +
    (if i ∈ Z then -((1 + lam) * a * e) else 0) + (if i ∈ C then lam * a * b else 0)
  have hsum : ∑ i, c i = 0 := by
    simp only [c, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, ← ha, ← hb, ← he]
    ring
  have hc2 : ∀ i, c i ^ 2 = (if i ∈ Y then (b * e) ^ 2 else 0) +
      (if i ∈ Z then ((1 + lam) * a * e) ^ 2 else 0) +
      (if i ∈ C then (lam * a * b) ^ 2 else 0) := by
    intro i
    by_cases h1 : i ∈ Y
    · have h2 : i ∉ Z := hYZ i h1
      have h3 : i ∉ C := fun h => hCY i h h1
      simp [c, h1, h2, h3]
    · by_cases h2 : i ∈ Z
      · have h3 : i ∉ C := fun h => hCZ i h h2
        simp [c, h1, h2, h3]
      · by_cases h3 : i ∈ C
        · simp [c, h1, h2, h3]
        · simp [c, h1, h2, h3]
  have hsq : ∑ i, c i ^ 2 =
      a * (b * e) ^ 2 + b * ((1 + lam) * a * e) ^ 2 + e * (lam * a * b) ^ 2 := by
    simp only [hc2, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, ← ha, ← hb, ← he]
  have hcY : ∀ i ∈ Y, c i = b * e := by
    intro i h1
    have h2 : i ∉ Z := hYZ i h1
    have h3 : i ∉ C := fun h => hCY i h h1
    simp [c, h1, h2, h3]
  have hcC : ∀ i ∈ C, c i = lam * a * b := by
    intro i h3
    simp [c, h3, hCY i h3, hCZ i h3]
  have hcZ : ∀ i ∈ Z, c i = -((1 + lam) * a * e) := by
    intro i h2
    have h1 : i ∉ Y := fun h => hYZ i h h2
    have h3 : i ∉ C := fun h => hCZ i h h2
    simp [c, h1, h2, h3]
  have hcpos : ∀ i, i ∉ Z → 0 ≤ c i := by
    intro i hi
    simp only [c, hi, ite_false, add_zero]
    have : 0 ≤ b * e := mul_nonneg hb0 he0
    have : 0 ≤ lam * a * b := by positivity
    split_ifs <;> linarith
  have hZzero : ∀ i j, (negGraph w α).Adj i j → i ∈ Z → j ∉ Z → c j = 0 := by
    intro i j hij hi hj
    have h1 : j ∉ Y := fun h => hYZ' j h i hi hij.symm
    have h3 : j ∉ C := fun h => hnadj j h i hi hij.symm
    simp [c, h1, hj, h3]
  have hnn : ∀ i j, (negGraph w α).Adj i j → 0 ≤ c i * c j := by
    intro i j hij
    by_cases hi : i ∈ Z
    · by_cases hj : j ∈ Z
      · rw [hcZ i hi, hcZ j hj]
        nlinarith
      · rw [hZzero i j hij hi hj, mul_zero]
    · by_cases hj : j ∈ Z
      · rw [hZzero j i hij.symm hj hi, zero_mul]
      · exact mul_nonneg (hcpos i hi) (hcpos j hj)
  have hT : ∀ p ∈ (Y ×ˢ C) ∪ (C ×ˢ Y), (negGraph w α).Adj p.1 p.2 := by
    intro p hp
    rcases mem_union.1 hp with hp | hp
    · rw [mem_product] at hp
      exact (hadj _ hp.2 _ hp.1).symm
    · rw [mem_product] at hp
      exact hadj _ hp.1 _ hp.2
  have hdisj : Disjoint Y C := by
    rw [Finset.disjoint_left]
    exact fun x hx hxC => hCY x hxC hx
  have hTsum : ∑ p ∈ (Y ×ˢ C) ∪ (C ×ˢ Y), c p.1 * c p.2 =
      2 * (a * e) * (b * e * (lam * a * b)) := by
    rw [sum_union (disjoint_product.2 (Or.inl hdisj))]
    have e1 : ∑ p ∈ Y ×ˢ C, c p.1 * c p.2 = a * e * (b * e * (lam * a * b)) := by
      calc ∑ p ∈ Y ×ˢ C, c p.1 * c p.2 = ∑ _p ∈ Y ×ˢ C, b * e * (lam * a * b) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [mem_product] at hp
            rw [hcY _ hp.1, hcC _ hp.2]
        _ = _ := by rw [sum_const, card_product, nsmul_eq_mul, Nat.cast_mul, ha, he]
    have e2 : ∑ p ∈ C ×ˢ Y, c p.1 * c p.2 = a * e * (b * e * (lam * a * b)) := by
      calc ∑ p ∈ C ×ˢ Y, c p.1 * c p.2 = ∑ _p ∈ C ×ˢ Y, b * e * (lam * a * b) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [mem_product] at hp
            rw [hcY _ hp.2, hcC _ hp.1, mul_comm]
        _ = _ := by
              rw [sum_const, card_product, nsmul_eq_mul, Nat.cast_mul, ← ha, ← he]
              ring
    rw [e1, e2]
    ring
  have h1 := le_adjSum c hnn _ hT
  have h2 := adjSum_le hα.1 hw hwα c hsum
  rw [hTsum] at h1
  rw [hlam, hsq] at h2
  rw [← hb, ← he]
  rcases he0.lt_or_eq with he0 | he0
  · rcases hb0.lt_or_eq with hb0 | hb0
    · have hpos : 0 < lam * a * b * e := by positivity
      have : lam * a * b * e * (2 * a * b * e) ≤
          lam * a * b * e * (b * e + (1 + lam) ^ 2 * a * e + lam ^ 2 * a * b) := by
        nlinarith
      have h3 := le_of_mul_le_mul_left this hpos
      have hbe : b * e ≤ a * (b * e) := le_mul_of_one_le_left (by positivity) ha1
      have h4 : a * (b * e) ≤ a * ((1 + lam) ^ 2 * e + lam ^ 2 * b) := by nlinarith
      have h5 := le_of_mul_le_mul_left h4 (by linarith)
      nlinarith
    · rw [← hb0]
      nlinarith
  · rw [← he0, zero_mul]
    positivity

/-- **Degree bound after switching.** If `V₁` is an independent set of size `2 M₁` and every
vertex outside `V₁` has at most `M₁` neighbours in `V₁`, then every vertex has bounded degree. -/
private lemma degree_le_core (hα : α ∈ Set.Ioo 0 1) (hw : ∀ i, ‖w i‖ = 1)
    (hwα : ∀ i j, i ≠ j → |inner ℝ (w i) (w j)| = α) {lam : ℝ}
    (hlam : (1 - α) / (2 * α) = lam) {D M₁ M₂ : ℕ}
    (hD : (D : ℝ) * (1 + lam) ^ 2 < M₁ * (D - lam ^ 2))
    (hM₁ : 2 * (1 + lam) ^ 2 ≤ M₁)
    (hM₂ : ∀ c : ℕ, (c : ℝ) ≤ 2 * lam ^ 2 → c ≤ M₂)
    (V₁ : Finset (Fin N)) (hcard : V₁.card = 2 * M₁)
    (hind : ∀ i ∈ V₁, ∀ j ∈ V₁, ¬ (negGraph w α).Adj i j)
    (hfew : ∀ i ∉ V₁, (V₁.filter ((negGraph w α).Adj i)).card ≤ M₁) (i : Fin N) :
    (negGraph w α).degree i ≤ D + (2 * M₁ + 2 ^ (2 * M₁) * M₂) := by
  have hlam0 : 0 < lam := by
    rw [← hlam]
    have := hα.1
    have := hα.2
    apply div_pos <;> linarith
  set G := negGraph w α with hG
  let V₂ : Finset (Fin N) := univ.filter (fun j => j ∉ V₁ ∧ ∀ x ∈ V₁, ¬ G.Adj j x)
  let W' : Finset (Fin N) := univ.filter (fun j => j ∉ V₁ ∧ ∃ x ∈ V₁, G.Adj j x)
  let f : Fin N → Finset (Fin N) := fun j => V₁.filter (G.Adj j)
  have hW' : W'.card ≤ M₂ * 2 ^ (2 * M₁) := by
    have hmaps : ∀ j ∈ W', f j ∈ V₁.powerset := fun j _ => mem_powerset.2 (filter_subset _ _)
    refine (Finset.card_le_mul_card_image_of_maps_to hmaps M₂ ?_).trans ?_
    · intro Y _
      by_cases hF : ({x ∈ W' | f x = Y} : Finset (Fin N)).Nonempty
      · obtain ⟨j₀, hj₀⟩ := hF
        rw [mem_filter] at hj₀
        obtain ⟨hj₀W, rfl⟩ := hj₀
        have hj₀' := (mem_filter.1 hj₀W).2
        have hYne : (f j₀).Nonempty := by
          obtain ⟨x, hx, hadj⟩ := hj₀'.2
          exact ⟨x, mem_filter.2 ⟨hx, hadj⟩⟩
        have hYle : (f j₀).card ≤ M₁ := hfew j₀ hj₀'.1
        have hYsub : f j₀ ⊆ V₁ := filter_subset _ _
        have hZcard : (V₁ \ f j₀).card + (f j₀).card = 2 * M₁ := by
          rw [card_sdiff_add_card_eq_card hYsub, hcard]
        have hb := class_bound hα hw hwα hlam (f j₀) (V₁ \ f j₀) {x ∈ W' | f x = f j₀}
          (fun y hy hy' => (mem_sdiff.1 hy').2 hy)
          (fun y hy z hz => hind y (hYsub hy) z (mem_sdiff.1 hz).1)
          (fun x hx hxY => (mem_filter.1 (mem_filter.1 hx).1).2.1 (hYsub hxY))
          (fun x hx hxZ => (mem_filter.1 (mem_filter.1 hx).1).2.1 (mem_sdiff.1 hxZ).1)
          (fun x hx y hy => by
            have hfx := (mem_filter.1 hx).2
            rw [← hfx] at hy
            exact (mem_filter.1 hy).2)
          (fun x hx z hz hxz => by
            have hfx := (mem_filter.1 hx).2
            have hz' : z ∈ f x := mem_filter.2 ⟨(mem_sdiff.1 hz).1, hxz⟩
            rw [hfx] at hz'
            exact (mem_sdiff.1 hz).2 hz')
          hYne
        apply hM₂
        have hbM : (M₁ : ℝ) ≤ (V₁ \ f j₀).card := by exact_mod_cast (by omega)
        set b : ℝ := ((V₁ \ f j₀).card : ℝ)
        set e : ℝ := (({x ∈ W' | f x = f j₀} : Finset (Fin N)).card : ℝ)
        have he0 : 0 ≤ e := Nat.cast_nonneg _
        have hbpos : 0 < b := by nlinarith
        have : e * b ≤ 2 * lam ^ 2 * b := by nlinarith
        exact le_of_mul_le_mul_right this hbpos
      · rw [not_nonempty_iff_eq_empty.1 hF, card_empty]
        exact Nat.zero_le _
    · rw [card_powerset, hcard]
  have hV₂c : (univ \ V₂).card ≤ 2 * M₁ + 2 ^ (2 * M₁) * M₂ := by
    calc (univ \ V₂).card ≤ (V₁ ∪ W').card := by
          refine card_le_card fun j hj => ?_
          simp only [V₂, W', mem_sdiff, mem_univ, true_and, mem_filter, not_and, not_forall,
            not_not, mem_union] at hj ⊢
          by_cases hj1 : j ∈ V₁
          · exact Or.inl hj1
          · obtain ⟨x, hx, hxa⟩ := hj hj1
            exact Or.inr ⟨hj1, x, hx, hxa⟩
      _ ≤ V₁.card + W'.card := card_union_le _ _
      _ ≤ _ := by rw [hcard, mul_comm (2 ^ (2 * M₁))]; omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hi : i ∈ V₁
  · calc (G.neighborFinset i).card ≤ (univ \ V₂).card := by
          refine card_le_card fun j hj => ?_
          rw [SimpleGraph.mem_neighborFinset] at hj
          simp only [V₂, mem_sdiff, mem_univ, true_and, mem_filter, not_and, not_forall,
            not_not]
          intro _
          exact ⟨i, hi, hj.symm⟩
      _ ≤ _ := by omega
  · let P := V₂.filter (G.Adj i)
    have hP : P.card < D := by
      by_contra hcon
      replace hcon := not_lt.1 hcon
      obtain ⟨L, hLP, hLc⟩ := exists_subset_card_eq hcon
      let X := V₁.filter (fun x => ¬ G.Adj i x)
      have hXc : M₁ ≤ X.card := by
        have h1 : (V₁.filter (G.Adj i)).card + X.card = V₁.card :=
          card_filter_add_card_filter_not _
        have h2 : (V₁.filter (G.Adj i)).card ≤ M₁ := hfew i hi
        omega
      have hLV₂ : ∀ l ∈ L, l ∈ V₂ := fun l hl => (mem_filter.1 (hLP hl)).1
      have hs := star_bound hα hw hwα hlam X L i
        (fun h => hi (mem_filter.1 h).1)
        (fun x hx => (mem_filter.1 hx).2)
        (fun l hl hlX => (mem_filter.1 (hLV₂ l hl)).2.1 (mem_filter.1 hlX).1)
        (fun l hl x hx => (mem_filter.1 (hLV₂ l hl)).2.2 x (mem_filter.1 hx).1)
        (fun l hl => (mem_filter.1 (hLP hl)).2)
      rw [hLc] at hs
      have hXr : (M₁ : ℝ) ≤ X.card := by exact_mod_cast hXc
      have hDpos : 0 < (D : ℝ) - lam ^ 2 := by
        by_contra hneg
        replace hneg := not_lt.1 hneg
        have : (M₁ : ℝ) * (D - lam ^ 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg
        have : (0 : ℝ) ≤ D * (1 + lam) ^ 2 := by positivity
        linarith
      nlinarith [mul_le_mul_of_nonneg_right hXr hDpos.le]
    calc (G.neighborFinset i).card ≤ ((univ \ V₂) ∪ P).card := by
          refine card_le_card fun j hj => ?_
          rw [SimpleGraph.mem_neighborFinset] at hj
          by_cases hj2 : j ∈ V₂
          · exact mem_union_right _ (mem_filter.2 ⟨hj2, hj⟩)
          · exact mem_union_left _ (mem_sdiff.2 ⟨mem_univ _, hj2⟩)
      _ ≤ (univ \ V₂).card + P.card := card_union_le _ _
      _ ≤ _ := by omega

end Switching

/-- **Switching to bounded degree.** For $0 < \alpha < 1$ there is $\Delta \in \mathbb{N}$ such that
for every family $v_1, \dots, v_N$ of unit vectors in $\mathbb{R}^d$ with
$|\langle v_i, v_j \rangle| = \alpha$ for $i \ne j$, there are signs $s_i \in \{1, -1\}$ such
that in the graph joining $i \ne j$ when $\langle s_i v_i, s_j v_j \rangle = -\alpha$, every vertex
has degree at most $\Delta$.

Source: Z. Jiang, J. Tidor, Y. Yao, S. Zhang, and Y. Zhao, *Equiangular lines with a fixed
angle*, Ann. of Math. (2) 194 (2021), Theorem 2.1. -/
theorem exists_signs_degree_le {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ∃ Δ : ℕ, ∀ (d N : ℕ) (v : Fin N → EuclideanSpace ℝ (Fin d)),
      (∀ i, ‖v i‖ = 1) → (∀ i j, i ≠ j → |inner ℝ (v i) (v j)| = α) →
      ∃ s : Fin N → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
        ∀ i, (negGraph (fun j => s j • v j) α).degree i ≤ Δ := by
  obtain ⟨hα0, hα1⟩ := hα
  set lam := (1 - α) / (2 * α) with hlamdef
  have hlam0 : 0 < lam := div_pos (by linarith) (by linarith)
  set D : ℕ := ⌊lam ^ 2⌋₊ + 1 with hDdef
  have hD : lam ^ 2 < D := by
    rw [hDdef]
    push_cast
    exact Nat.lt_floor_add_one _
  set M₁ : ℕ := ⌈2 * (1 + lam) ^ 2⌉₊ + ⌈D * (1 + lam) ^ 2 / (D - lam ^ 2)⌉₊ + 1 with hM₁def
  have hM₁a : 2 * (1 + lam) ^ 2 ≤ M₁ := by
    rw [hM₁def]
    push_cast
    have := Nat.le_ceil (2 * (1 + lam) ^ 2)
    have : (0 : ℝ) ≤ ⌈D * (1 + lam) ^ 2 / (D - lam ^ 2)⌉₊ := Nat.cast_nonneg _
    linarith
  have hM₁b : (D : ℝ) * (1 + lam) ^ 2 < M₁ * (D - lam ^ 2) := by
    have h1 : D * (1 + lam) ^ 2 / (D - lam ^ 2) < M₁ := by
      rw [hM₁def]
      push_cast
      have := Nat.le_ceil (D * (1 + lam) ^ 2 / (D - lam ^ 2))
      have : (0 : ℝ) ≤ ⌈2 * (1 + lam) ^ 2⌉₊ := Nat.cast_nonneg _
      linarith
    rwa [div_lt_iff₀ (by linarith)] at h1
  set M₂ : ℕ := ⌊2 * lam ^ 2⌋₊ with hM₂def
  have hM₂ : ∀ c : ℕ, (c : ℝ) ≤ 2 * lam ^ 2 → c ≤ M₂ := fun c hc => Nat.le_floor hc
  set M₀ : ℕ := ⌊1 / α⌋₊ + 2 with hM₀def
  obtain ⟨R, hR⟩ := RamseyErdosLowerBound.exists_classicalRamsey M₀ (2 * M₁)
  refine ⟨R + (D + (2 * M₁ + 2 ^ (2 * M₁) * M₂)), fun d N v hv hvα => ?_⟩
  by_cases hN : N < R
  · refine ⟨fun _ => 1, fun _ => Or.inl rfl, fun i => ?_⟩
    refine le_trans (Nat.le_of_lt (lt_of_lt_of_eq (SimpleGraph.degree_lt_card_verts i)
      (Fintype.card_fin N))) ?_
    omega
  replace hN := not_lt.1 hN
  have hRN := RamseyErdosLowerBound.classicalRamsey_mono hN hR
  set G₀ := negGraph v α with hG₀
  rcases hRN G₀ with hcl | hcl
  · exfalso
    rw [← SimpleGraph.not_cliqueFree_iff_top_isContained] at hcl
    simp only [SimpleGraph.CliqueFree, not_forall, not_not] at hcl
    obtain ⟨S, hS⟩ := hcl
    have h := clique_card_le hα0 hv hvα S (fun i hi j hj hij => hS.isClique hi hj hij)
    rw [hS.card_eq, hM₀def] at h
    push_cast at h
    have h1 : 1 / α < (⌊1 / α⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hα0] at h1
    nlinarith
  rw [← SimpleGraph.not_cliqueFree_iff_top_isContained] at hcl
  simp only [SimpleGraph.CliqueFree, not_forall, not_not] at hcl
  obtain ⟨V₁, hV₁⟩ := hcl
  have hind₀ : ∀ i ∈ V₁, ∀ j ∈ V₁, ¬ G₀.Adj i j := by
    intro i hi j hj hadj
    exact ((SimpleGraph.compl_adj _ _ _).1 (hV₁.isClique hi hj hadj.1)).2 hadj
  let s : Fin N → ℝ := fun i =>
    if i ∉ V₁ ∧ M₁ < (V₁.filter (G₀.Adj i)).card then -1 else 1
  have hs : ∀ i, s i = 1 ∨ s i = -1 := by
    intro i
    by_cases h : i ∉ V₁ ∧ M₁ < (V₁.filter (G₀.Adj i)).card
    · exact Or.inr (by simp [s, h.1, h.2])
    · exact Or.inl (by simp only [s, h, ite_false])
  have hsabs : ∀ i, |s i| = 1 := by
    intro i
    rcases hs i with h | h <;> simp [h]
  refine ⟨s, hs, fun i => ?_⟩
  set w : Fin N → EuclideanSpace ℝ (Fin d) := fun j => s j • v j with hwdef
  have hinner : ∀ i j, inner ℝ (w i) (w j) = s i * s j * inner ℝ (v i) (v j) := by
    intro i j
    simp only [hwdef, real_inner_smul_left, real_inner_smul_right]
    ring
  have hw : ∀ i, ‖w i‖ = 1 := by
    intro i
    simp only [hwdef, norm_smul, Real.norm_eq_abs, hsabs, hv, one_mul]
  have hwα : ∀ i j, i ≠ j → |inner ℝ (w i) (w j)| = α := by
    intro i j hij
    rw [hinner, abs_mul, abs_mul, hsabs, hsabs, hvα i j hij, one_mul, one_mul]
  have hsV : ∀ i ∈ V₁, s i = 1 := by
    intro i hi
    have h : ¬ (i ∉ V₁ ∧ M₁ < (V₁.filter (G₀.Adj i)).card) := fun h => h.1 hi
    simp only [s, h, ite_false]
  -- adjacency after switching
  have hpos : ∀ i j, s i * s j = 1 → ((negGraph w α).Adj i j ↔ G₀.Adj i j) := by
    intro i j hij
    change (i ≠ j ∧ inner ℝ (w i) (w j) = -α) ↔ (i ≠ j ∧ inner ℝ (v i) (v j) = -α)
    rw [hinner, hij, one_mul]
  have hneg : ∀ i j, i ≠ j → s i * s j = -1 → ((negGraph w α).Adj i j ↔ ¬ G₀.Adj i j) := by
    intro i j hij hs'
    change (i ≠ j ∧ inner ℝ (w i) (w j) = -α) ↔ ¬ (i ≠ j ∧ inner ℝ (v i) (v j) = -α)
    rw [hinner, hs']
    rcases (abs_eq hα0.le).1 (hvα i j hij) with h | h
    · rw [h]
      constructor
      · intro _ h'
        linarith [h'.2]
      · intro _
        exact ⟨hij, by ring⟩
    · rw [h]
      constructor
      · intro h'
        exfalso
        linarith [h'.2]
      · intro h'
        exact absurd ⟨hij, rfl⟩ h'
  have hind : ∀ i ∈ V₁, ∀ j ∈ V₁, ¬ (negGraph w α).Adj i j := by
    intro i hi j hj
    rw [hpos i j (by rw [hsV i hi, hsV j hj, one_mul])]
    exact hind₀ i hi j hj
  have hfew : ∀ i ∉ V₁, (V₁.filter ((negGraph w α).Adj i)).card ≤ M₁ := by
    intro i hi
    by_cases hc : M₁ < (V₁.filter (G₀.Adj i)).card
    · have hsi : s i = -1 := by simp [s, hi, hc]
      have heq : V₁.filter ((negGraph w α).Adj i) = V₁.filter (fun j => ¬ G₀.Adj i j) := by
        refine Finset.filter_congr fun j hj => ?_
        exact hneg i j (fun h => hi (h ▸ hj)) (by rw [hsi, hsV j hj]; ring)
      rw [heq]
      have h1 : (V₁.filter (G₀.Adj i)).card + (V₁.filter (fun j => ¬ G₀.Adj i j)).card =
          V₁.card := card_filter_add_card_filter_not _
      rw [hV₁.card_eq] at h1
      omega
    · have hsi : s i = 1 := by
        have h : ¬ (i ∉ V₁ ∧ M₁ < (V₁.filter (G₀.Adj i)).card) := fun h => hc h.2
        simp only [s, h, ite_false]
      have heq : V₁.filter ((negGraph w α).Adj i) = V₁.filter (G₀.Adj i) := by
        refine Finset.filter_congr fun j hj => ?_
        exact hpos i j (by rw [hsi, hsV j hj, one_mul])
      rw [heq]
      omega
  have := degree_le_core ⟨hα0, hα1⟩ hw hwα hlamdef.symm hM₁b hM₁a hM₂ V₁ hV₁.card_eq hind
    hfew i
  omega

end MathlibExt.Combinatorics.EquiangularLines
