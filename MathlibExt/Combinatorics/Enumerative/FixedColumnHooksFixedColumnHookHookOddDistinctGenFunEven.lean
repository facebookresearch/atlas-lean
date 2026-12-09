/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FixedColumnHooks
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Fixed column hooks of size $k$ in odd distinct partitions, even column

The hook equations determine a unique row. Distinct odd parts split above and below the
hook, with smaller odd parts chosen independently.

Source: Philip Cuthbertson, *Fixed Hooks in Arbitrary Columns of Partitions*, INTEGERS 25
(2025), Article A28, Theorem 14 (`integers-2025-A28-thm-14`), even `m`.
-/

namespace MetaMathlibExt

open Finset PowerSeries MathlibExt

private def stride (a : ℕ) : ℕ ↪ ℕ where
  toFun i := a + 2 * i
  inj' := by intro i j h; change a + 2 * i = a + 2 * j at h; omega

@[simp] private theorem stride_apply (a i : ℕ) : stride a i = a + 2 * i := rfl

private theorem weighted_stride (q : ℚ⟦X⟧) (n b a : ℕ) :
    ∑ t ∈ ((range n).map (stride a)).powersetCard b, q ^ (∑ i ∈ t, i) =
      q ^ (b * a + 2 * b.choose 2) * gaussBinom (q ^ 2) n b := by
  induction n generalizing b a with
  | zero =>
    cases b with
    | zero => simp
    | succ b => rw [powersetCard_eq_empty.mpr (by simp)]; simp
  | succ n ih =>
    cases b with
    | zero => simp
    | succ b =>
      have hs : (range (n + 1)).map (stride a) =
          insert a ((range n).map (stride (a + 2))) := by
        ext x
        simp only [mem_map, mem_range, mem_insert]
        constructor
        · rintro ⟨i, hi, rfl⟩
          cases i with
          | zero => exact Or.inl (by simp only [stride_apply, Nat.mul_zero, Nat.add_zero])
          | succ i => exact Or.inr ⟨i, by omega, by simp only [stride_apply]; omega⟩
        · rintro (rfl | ⟨i, hi, rfl⟩)
          · exact ⟨0, by omega, by simp only [stride_apply, Nat.mul_zero, Nat.add_zero]⟩
          · exact ⟨i + 1, by omega, by simp only [stride_apply]; omega⟩
      have ha : a ∉ (range n).map (stride (a + 2)) := by
        simp only [mem_map, stride_apply]
        rintro ⟨i, _, hi⟩
        omega
      rw [hs, powersetCard_succ_insert ha, sum_union]
      · rw [sum_image]
        · have he : (∑ t ∈ ((range n).map (stride (a + 2))).powersetCard b,
              q ^ (∑ i ∈ insert a t, i)) =
              q ^ a * ∑ t ∈ ((range n).map (stride (a + 2))).powersetCard b,
                q ^ (∑ i ∈ t, i) := by
            rw [mul_sum]
            apply sum_congr rfl
            intro t ht
            rw [sum_insert (fun h => ha ((mem_powersetCard.mp ht).1 h)), pow_add]
          rw [he, ih, ih, gaussBinom_succ_succ]
          simp only [Nat.succ_eq_add_one, Nat.choose_succ_succ, Nat.choose_one_right,
            pow_add, pow_mul, pow_succ]
          ring
        · intro s hs t ht h
          have hsa : a ∉ s := fun h => ha ((mem_powersetCard.mp hs).1 h)
          have hta : a ∉ t := fun h => ha ((mem_powersetCard.mp ht).1 h)
          simpa [hsa, hta] using congrArg (erase · a) h
      · apply disjoint_left.mpr
        intro t ht ht'
        obtain ⟨s, _, rfl⟩ := mem_image.mp ht'
        exact ha ((mem_powersetCard.mp ht).1 (mem_insert_self a s))

private theorem coeff_gauss_even (n d : ℕ) (f : ℚ⟦X⟧) :
    coeff n (f * gaussBinom (X ^ 2) (n + d) d) =
      coeff n (f * (qPochFin (X ^ 2) d)⁻¹) := by
  have hp (r : ℕ) : constantCoeff (qPochFin ((X : ℚ⟦X⟧) ^ 2) r) = 1 := by
    simp [qPochFin, map_prod]
  have he : gaussBinom ((X : ℚ⟦X⟧) ^ 2) (n + d) d =
      (qPochFin (X ^ 2) d)⁻¹ * ∏ i ∈ range d, (1 - (X ^ 2) ^ (n + 1 + i)) := by
    rw [mul_comm ((qPochFin (X ^ 2) d)⁻¹)]
    apply (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [hp])).mpr
    have hn : IsUnit (qPochFin ((X : ℚ⟦X⟧) ^ 2) n) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hp])
    apply hn.mul_right_cancel
    have hg := gaussBinom_mul_qPochFin_mul_qPochFin
      ((X : ℚ⟦X⟧) ^ 2) (n + d) d (by omega)
    rw [Nat.add_sub_cancel] at hg
    rw [hg, qPochFin, prod_range_add]
    simp [qPochFin, Nat.add_assoc, Nat.add_comm 1, mul_comm]
  rw [he, ← mul_assoc]
  apply coeff_mul_prod_one_sub_of_lt_order
  intro i _
  rw [← pow_mul, order_X_pow]
  norm_cast
  omega

private theorem even_hook_indices (m l : ℕ) (hme : Even m) (hl : Even l)
    (hm : 1 ≤ m) (hlp : 1 ≤ l) :
    Odd (m + l - 1) ∧ Odd (m + l + 1) ∧ Odd (m + 1) := by
  rw [Nat.even_iff] at hme hl
  simp only [Nat.odd_iff]
  omega

private theorem even_hook_exponent (m k d l : ℕ) (h : ℤ) (hm : 1 ≤ m)
    (hd : (d : ℤ) = k - h - 1) (hlp : 1 ≤ l) (hlk : l ≤ k) :
    ((k : ℤ) - l + (m - 1) * (2 * k - h - l) + k + l * (k - h - 1) +
        2 * (((k : ℤ) - h).toNat.choose 2 : ℕ) +
        2 * ((k - l).choose 2 : ℕ)).toNat =
      m + l - 1 + d * (m + l + 1) + (k - l) * (m + 1) +
        2 * d.choose 2 + 2 * (k - l).choose 2 := by
  have hr : ((k : ℤ) - h).toNat = d + 1 := by omega
  have ha : ((m + l - 1 : ℕ) : ℤ) = m + l - 1 := by omega
  have hb : ((k - l : ℕ) : ℤ) = k - l := by omega
  rw [hr, Nat.choose_succ_succ, Nat.choose_one_right]
  have hh : h = k - d - 1 := by omega
  have he : (k : ℤ) - l + (m - 1) * (2 * k - h - l) + k + l * (k - h - 1) +
      2 * (d + d.choose 2 : ℕ) + 2 * ((k - l).choose 2 : ℕ) =
      ((m + l - 1 + d * (m + l + 1) + (k - l) * (m + 1) +
        2 * d.choose 2 + 2 * (k - l).choose 2 : ℕ) : ℤ) := by
    push_cast
    rw [ha, hb, hh]
    ring
  rw [he, Int.toNat_natCast]

private theorem even_hook_top (k l : ℕ) (hle : Even l) (hlp : 1 ≤ l) :
    ((k : ℤ) - l + (3 * l - 2 * k - 2) / 2).toNat = (l - 2) / 2 := by
  rw [Nat.even_iff] at hle
  omega

private theorem rows_of_distinct (n r : ℕ) (p : n.Partition) (s : Finset ℕ)
    (hp : p.parts = s.val) (hr : 1 ≤ r) (hrs : r ≤ s.card) :
    partitionRowLen p r ∈ s ∧ (s.filter (partitionRowLen p r < ·)).card + 1 = r := by
  let e := s.orderEmbOfFin rfl
  let f : Fin s.card ↪ ℕ := Fin.revPerm.toEmbedding.trans e.toEmbedding
  have hf : StrictAnti f := e.strictMono.comp_strictAnti Fin.rev_strictAnti
  have hs : univ.map f = s := by
    rw [show f = Fin.revPerm.toEmbedding.trans e.toEmbedding from rfl, ← map_map]
    simp [e]
  let j : Fin s.card := ⟨r - 1, by omega⟩
  have ha : f j ∈ s :=
    (congrArg (fun t : Finset ℕ => f j ∈ t) hs).mp (mem_map.mpr ⟨j, mem_univ _, rfl⟩)
  have hcol (b : ℕ) : partitionColLen p b =
      (univ.filter (fun i : Fin s.card => b ≤ f i)).card := by
    rw [partitionColLen, hp, ← filter_val]
    change (s.filter (b ≤ ·)).card = _
    have he := congrArg (fun t : Finset ℕ => (t.filter (b ≤ ·)).card) hs
    simpa only [filter_map, card_map, Function.comp_def] using he.symm
  have hb (b : ℕ) : r ≤ partitionColLen p b ↔ b ≤ f j := by
    rw [hcol]
    have ht := Tuple.lt_card_ge_iff_apply_ge_of_antitone (j := j) (a := b) hf.antitone
    change r - 1 < _ ↔ _ at ht
    constructor
    · intro h
      exact ht.mp (by omega)
    · intro h
      have := ht.mpr h
      omega
  have han : f j ≤ n := p.le_of_mem_parts (by simpa [hp] using ha)
  have hap : 1 ≤ f j := p.parts_pos (by simpa [hp] using ha)
  have he : (Icc 1 n).filter (fun b => r ≤ partitionColLen p b) = Icc 1 (f j) := by
    ext b
    simp only [mem_filter, mem_Icc, hb]
    omega
  have hrow : partitionRowLen p r = f j := by
    rw [partitionRowLen, he, Nat.card_Icc]
    omega
  refine ⟨hrow ▸ ha, ?_⟩
  rw [hrow]
  have hcard := congrArg (fun t : Finset ℕ => (t.filter (f j < ·)).card) hs
  rw [filter_map, card_map] at hcard
  rw [← hcard]
  have he' : univ.filter (fun i : Fin s.card => f j < f i) =
      univ.filter (fun i : Fin s.card => i.val < j.val) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, hf.lt_iff_gt, Fin.lt_def]
  change (univ.filter (fun i : Fin s.card => f j < f i)).card + 1 = r
  rw [he', Fin.card_filter_val_lt]
  dsimp [j]
  omega

private def shapes (n m k d : ℕ) : Finset (Σ _ : ℕ, Finset ℕ × Finset ℕ × Finset ℕ) :=
  ((Icc ((2 * k + 2) / 3) k).filter Even).sigma fun l =>
    ((range (n + d)).map (stride (m + l + 1))).powersetCard d ×ˢ
      (((range ((l - 2) / 2)).map (stride (m + 1))).powersetCard (k - l) ×ˢ
        ((range (m / 2)).map (stride 1)).powerset)

private theorem mem_shapes {n m k d l : ℕ} {u b c : Finset ℕ} :
    (⟨l, u, b, c⟩ : Σ _ : ℕ, Finset ℕ × Finset ℕ × Finset ℕ) ∈ shapes n m k d ↔
      l ∈ (Icc ((2 * k + 2) / 3) k).filter Even ∧
      u ∈ ((range (n + d)).map (stride (m + l + 1))).powersetCard d ∧
      b ∈ ((range ((l - 2) / 2)).map (stride (m + 1))).powersetCard (k - l) ∧
      c ∈ ((range (m / 2)).map (stride 1)).powerset := by
  simp [shapes, and_assoc]

private theorem shape_bounds {n m k d : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (t : Σ _ : ℕ, Finset ℕ × Finset ℕ × Finset ℕ) (ht : t ∈ shapes n m k d) :
    2 ≤ t.1 ∧ t.1 ≤ k ∧ Even t.1 ∧
      (∀ x ∈ t.2.1, m + t.1 ≤ x) ∧
      (∀ x ∈ t.2.2.1, m ≤ x ∧ x < m + t.1 - 1) ∧
      (∀ x ∈ t.2.2.2, 1 ≤ x ∧ x < m) := by
  obtain ⟨l, u, b, c⟩ := t
  obtain ⟨hl, hu, hb, hc⟩ := mem_shapes.mp ht
  obtain ⟨hll, hle⟩ := mem_filter.mp hl
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hll
  have hl2 : 2 ≤ l := by have := hle; rw [Nat.even_iff] at this; omega
  refine ⟨hl2, hhi, hle, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp ((mem_powersetCard.mp hu).1 hx)
    simp only [stride_apply]
    omega
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_map.mp ((mem_powersetCard.mp hb).1 hx)
    have hi' := mem_range.mp hi
    simp only [stride_apply]
    constructor <;> omega
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_map.mp ((mem_powerset.mp hc) hx)
    have hi' := mem_range.mp hi
    simp only [stride_apply]
    constructor <;> omega

private theorem shape_parities {n m k d : ℕ} (hm : 1 ≤ m) (hme : Even m)
    (hk : 1 ≤ k) (t : Σ _ : ℕ, Finset ℕ × Finset ℕ × Finset ℕ) (ht : t ∈ shapes n m k d) :
    ∀ x ∈ (t.2.1 ∪ {m + t.1 - 1} ∪ t.2.2.1 ∪ t.2.2.2), Odd x := by
  obtain ⟨hl2, _, hle, _, _, _⟩ := shape_bounds hm hk t ht
  obtain ⟨ha, hu, hb⟩ := even_hook_indices m t.1 hme hle hm (by omega)
  obtain ⟨_, htU, htB, htC⟩ := mem_shapes.mp ht
  intro x hx
  simp only [mem_union, mem_singleton] at hx
  rcases hx with ((hxu | rfl) | hxb) | hxc
  · obtain ⟨i, _, rfl⟩ := mem_map.mp ((mem_powersetCard.mp htU).1 hxu)
    rw [stride_apply, Nat.odd_iff] at *
    omega
  · exact ha
  · obtain ⟨i, _, rfl⟩ := mem_map.mp ((mem_powersetCard.mp htB).1 hxb)
    rw [stride_apply, Nat.odd_iff] at *
    omega
  · obtain ⟨i, _, rfl⟩ := mem_map.mp ((mem_powerset.mp htC) hxc)
    rw [stride_apply, Nat.odd_iff]
    omega

private theorem shape_separated {n m k d : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (t : Σ _ : ℕ, Finset ℕ × Finset ℕ × Finset ℕ) (ht : t ∈ shapes n m k d) :
    Disjoint t.2.1 {m + t.1 - 1} ∧
      Disjoint (t.2.1 ∪ {m + t.1 - 1}) t.2.2.1 ∧
      Disjoint ((t.2.1 ∪ {m + t.1 - 1}) ∪ t.2.2.1) t.2.2.2 := by
  obtain ⟨hl, _, _, hu, hb, hc⟩ := shape_bounds hm hk t ht
  refine ⟨disjoint_left.mpr ?_, disjoint_left.mpr ?_, disjoint_left.mpr ?_⟩
  · intro x hx hxa
    have hxu := hu x hx
    have hxa' := mem_singleton.mp hxa
    omega
  · intro x hx hxb
    have hxb' := hb x hxb
    rcases mem_union.mp hx with hxu | hxa
    · have := hu x hxu
      omega
    · have := mem_singleton.mp hxa
      omega
  · intro x hx hxc
    have hxc' := hc x hxc
    rcases mem_union.mp hx with hx | hxb
    · rcases mem_union.mp hx with hxu | hxa
      · have := hu x hxu
        omega
      · have := mem_singleton.mp hxa
        omega
    · have := hb x hxb
      omega

private theorem parts_pos {n m k d : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (t : Σ _ : ℕ, Finset ℕ × Finset ℕ × Finset ℕ) (ht : t ∈ shapes n m k d) :
      ∀ x ∈ (t.2.1 ∪ {m + t.1 - 1} ∪ t.2.2.1 ∪ t.2.2.2), 1 ≤ x := by
  obtain ⟨hl, _, _, hu, hb, hc⟩ := shape_bounds hm hk t ht
  intro x hx
  simp only [mem_union, mem_singleton] at hx
  rcases hx with ((hxu | rfl) | hxb) | hxc
  · have := hu x hxu
    omega
  · omega
  · exact hm.trans (hb x hxb).1
  · exact (hc x hxc).1

private theorem parts_filters {n m k d : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (t : Σ _ : ℕ, Finset ℕ × Finset ℕ × Finset ℕ) (ht : t ∈ shapes n m k d) :
    (t.2.1 ∪ {m + t.1 - 1} ∪ t.2.2.1 ∪ t.2.2.2).filter (m + t.1 - 1 < ·) = t.2.1 ∧
      (t.2.1 ∪ {m + t.1 - 1} ∪ t.2.2.1 ∪ t.2.2.2).filter
        (fun x => m ≤ x ∧ x < m + t.1 - 1) = t.2.2.1 ∧
      (t.2.1 ∪ {m + t.1 - 1} ∪ t.2.2.1 ∪ t.2.2.2).filter (· < m) = t.2.2.2 := by
  obtain ⟨hl, _, _, hu, hb, hc⟩ := shape_bounds hm hk t ht
  refine ⟨?_, ?_, ?_⟩ <;> ext x <;>
    simp only [mem_filter, mem_union, mem_singleton]
  · constructor
    · rintro ⟨((hxu | rfl) | hxb) | hxc, h⟩
      · exact hxu
      · omega
      · have := hb x hxb
        omega
      · have := hc x hxc
        omega
    · intro hx
      have := hu x hx
      exact ⟨Or.inl (Or.inl (Or.inl hx)), by omega⟩
  · constructor
    · rintro ⟨((hxu | rfl) | hxb) | hxc, h⟩
      · have := hu x hxu
        omega
      · omega
      · exact hxb
      · have := hc x hxc
        omega
    · intro hx
      exact ⟨Or.inl (Or.inr hx), hb x hx⟩
  · constructor
    · rintro ⟨((hxu | rfl) | hxb) | hxc, h⟩
      · have := hu x hxu
        omega
      · omega
      · have := hb x hxb
        omega
      · exact hxc
    · intro hx
      exact ⟨Or.inr hx, (hc x hx).2⟩

private def qualifying (n m k : ℕ) (h : ℤ) : Finset n.Partition :=
  (Nat.Partition.odds n ∩ Nat.Partition.distincts n).filter fun p =>
    ((Icc 1 n).filter (fun s => IsFixedColumnHook p m s h ∧
      partitionHookLength p s m = k)).Nonempty

private theorem parts_col {n m k d : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (t : Σ _ : ℕ, Finset ℕ × Finset ℕ × Finset ℕ) (ht : t ∈ shapes n m k d) :
    ((t.2.1 ∪ {m + t.1 - 1} ∪ t.2.2.1 ∪ t.2.2.2).filter (m ≤ ·)).card = d + 1 + (k - t.1) := by
  obtain ⟨hl, _, _, hu, hb, hc⟩ := shape_bounds hm hk t ht
  obtain ⟨_, htU, htB, _⟩ := mem_shapes.mp ht
  have he : (t.2.1 ∪ {m + t.1 - 1} ∪ t.2.2.1 ∪ t.2.2.2).filter (m ≤ ·) =
    (t.2.1 ∪ {m + t.1 - 1}) ∪ t.2.2.1 := by
    ext x
    simp only [mem_filter, mem_union, mem_singleton]
    constructor
    · rintro ⟨hx | hxc, hx'⟩
      · exact hx
      · have := hc x hxc
        omega
    · intro hx
      refine ⟨Or.inl hx, ?_⟩
      rcases hx with (hxu | rfl) | hxb
      · have := hu x hxu
        omega
      · omega
      · exact (hb x hxb).1
  obtain ⟨h1, h2, _⟩ := shape_separated hm hk t ht
  rw [he, card_union_of_disjoint h2, card_union_of_disjoint h1, card_singleton,
    (mem_powersetCard.mp htU).2, (mem_powersetCard.mp htB).2]


private theorem shape_rows {N n m k d : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (t : Σ _ : ℕ, Finset ℕ × Finset ℕ × Finset ℕ) (ht : t ∈ shapes n m k d) (p : N.Partition)
    (hp : p.parts = (t.2.1 ∪ {m + t.1 - 1} ∪ t.2.2.1 ∪ t.2.2.2).val) :
    partitionRowLen p (d + 1) = m + t.1 - 1 ∧
      partitionColLen p m = d + 1 + (k - t.1) := by
  obtain ⟨hl, _, _, hu, hb, hc⟩ := shape_bounds hm hk t ht
  obtain ⟨_, hU, _, _⟩ := mem_shapes.mp ht
  have hdu : t.2.1.card = d := (mem_powersetCard.mp hU).2
  let a := m + t.1 - 1
  have ha : a ∈ (t.2.1 ∪ {m + t.1 - 1} ∪ t.2.2.1 ∪ t.2.2.2) := by simp [a]
  have hap : 1 ≤ a := by dsimp [a]; omega
  have han : a ≤ N := p.le_of_mem_parts (by simpa [hp] using ha)
  have hcol (j : ℕ) : partitionColLen p j =
      ((t.2.1 ∪ {m + t.1 - 1} ∪ t.2.2.1 ∪ t.2.2.2).filter (j ≤ ·)).card := by
    simp only [partitionColLen, hp, ← filter_val, card_val]
  have hnU : a ∉ t.2.1 := by
    intro h
    have := hu a h
    dsimp [a] at this
    omega
  have hsubA : insert a t.2.1 ⊆ (t.2.1 ∪ {m + t.1 - 1} ∪ t.2.2.1 ∪ t.2.2.2) := by
    intro x hx
    simp only [mem_union, mem_singleton]
    rcases mem_insert.mp hx with rfl | hx
    · exact Or.inl (Or.inl (Or.inr rfl))
    · exact Or.inl (Or.inl (Or.inl hx))
  have he : (Icc 1 N).filter (fun j => d + 1 ≤ partitionColLen p j) = Icc 1 a := by
    ext j
    simp only [mem_filter, mem_Icc, hcol]
    constructor
    · rintro ⟨⟨hj, _⟩, hcard⟩
      refine ⟨hj, ?_⟩
      by_contra! haj
      have hsub : (t.2.1 ∪ {m + t.1 - 1} ∪ t.2.2.1 ∪ t.2.2.2).filter (j ≤ ·) ⊆ t.2.1 := by
        intro x hx
        have hxf : x ∈ (t.2.1 ∪ {m + t.1 - 1} ∪ t.2.2.1 ∪ t.2.2.2).filter (a < ·) :=
          mem_filter.mpr ⟨(mem_filter.mp hx).1, haj.trans_le (mem_filter.mp hx).2⟩
        rwa [(parts_filters hm hk t ht).1] at hxf
      have hbound := card_le_card hsub
      rw [hdu] at hbound
      omega
    · rintro ⟨hj, hja⟩
      refine ⟨⟨hj, hja.trans han⟩, ?_⟩
      have hsub : insert a t.2.1 ⊆ (t.2.1 ∪ {m + t.1 - 1} ∪ t.2.2.1 ∪ t.2.2.2).filter (j ≤ ·) := by
        intro x hx
        refine mem_filter.mpr ⟨hsubA hx, ?_⟩
        rcases mem_insert.mp hx with rfl | hx
        · exact hja
        · have := hu x hx
          dsimp [a] at hja
          omega
      have hcard := card_le_card hsub
      rw [card_insert_of_notMem hnU, hdu] at hcard
      exact hcard
  refine ⟨?_, ?_⟩
  · rw [partitionRowLen, he, Nat.card_Icc]
    dsimp [a]
  · simpa only [partitionColLen, hp, ← filter_val, card_val] using parts_col hm hk t ht

private theorem shape_qualifies {n m k d : ℕ} {h : ℤ} (hm : 1 ≤ m)
    (hme : Even m) (hk : 1 ≤ k) (hd : (d : ℤ) = k - h - 1)
    (t : Σ _ : ℕ, Finset ℕ × Finset ℕ × Finset ℕ) (ht : t ∈ shapes n m k d) (p : n.Partition)
    (hp : p.parts = (t.2.1 ∪ {m + t.1 - 1} ∪ t.2.2.1 ∪ t.2.2.2).val) : p ∈ qualifying n m k h := by
  obtain ⟨hl, hlk, _, _, _, _⟩ := shape_bounds hm hk t ht
  obtain ⟨hr, hc⟩ := shape_rows hm hk t ht p hp
  have hn : d + 1 ≤ n := by
    have hs := p.parts_sum
    have hle : p.parts.card ≤ n := by
      have hsum : (∑ x ∈ (t.2.1 ∪ {m + t.1 - 1} ∪ t.2.2.1 ∪ t.2.2.2), x) = n := by
        simpa only [hp, sum_val, id] using hs
      have hbound : (t.2.1 ∪ {m + t.1 - 1} ∪ t.2.2.1 ∪ t.2.2.2).card ≤
          ∑ x ∈ (t.2.1 ∪ {m + t.1 - 1} ∪ t.2.2.1 ∪ t.2.2.2), x := by
        simpa using sum_le_sum (fun x hx => parts_pos hm hk t ht x hx)
      have hcard : p.parts.card = (t.2.1 ∪ {m + t.1 - 1} ∪ t.2.2.1 ∪ t.2.2.2).card := by
        simp only [hp, card_val]
      omega
    have hcolle : partitionColLen p m ≤ p.parts.card :=
      Multiset.card_le_card (Multiset.filter_le _ _)
    omega
  have hhook : partitionHookLength p (d + 1) m = k := by
    rw [partitionHookLength, hr, hc]
    omega
  apply mem_filter.mpr
  refine ⟨mem_inter.mpr ⟨?_, ?_⟩,
    ⟨d + 1, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hn⟩,
      ⟨⟨by omega, hm, by omega, ?_⟩, hhook⟩⟩⟩⟩
  · simp only [Nat.Partition.odds, Nat.Partition.restricted, mem_filter, mem_univ, true_and]
    intro x hx
    exact Nat.not_even_iff_odd.mpr
      (shape_parities hm hme hk t ht x (by simpa [hp] using hx))
  · simp only [Nat.Partition.distincts, mem_filter, mem_univ, true_and, hp]
    exact (t.2.1 ∪ {m + t.1 - 1} ∪ t.2.2.1 ∪ t.2.2.2).nodup
  · rw [hhook]
    omega

private theorem exists_shape {n m k d : ℕ} {h : ℤ} (hm : 1 ≤ m) (hme : Even m)
    (hd : (d : ℤ) = k - h - 1) (p : n.Partition) (hp : p ∈ qualifying n m k h) :
    ∃ t ∈ shapes n m k d, p.parts = (t.2.1 ∪ {m + t.1 - 1} ∪ t.2.2.1 ∪ t.2.2.2).val := by
  obtain ⟨hpod, r, hr⟩ := mem_filter.mp hp
  obtain ⟨hpo, hpd⟩ := mem_inter.mp hpod
  have hnodup : p.parts.Nodup := (mem_filter.mp hpd).2
  obtain ⟨hrn, hf, hhook⟩ := mem_filter.mp hr
  obtain ⟨hrpos, _, hma, hfix⟩ := hf
  let s := p.parts.toFinset
  have hs : p.parts = s.val := (Multiset.dedup_eq_self.mpr hnodup).symm
  let a := partitionRowLen p r
  change m ≤ a at hma
  have hre : r = d + 1 := by omega
  have hrs : r ≤ s.card := by
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (hm.trans hma)
    have hc := (mem_filter.mp hj).2
    have hle : partitionColLen p j ≤ s.card := by
      simpa [partitionColLen, hs, ← filter_val] using card_filter_le s (j ≤ ·)
    omega
  have ha : a ∈ s := (rows_of_distinct n r p s hs hrpos hrs).1
  have har : (s.filter (a < ·)).card + 1 = r := (rows_of_distinct n r p s hs hrpos hrs).2
  have ho (x : ℕ) (hx : x ∈ s) : Odd x :=
    Nat.not_even_iff_odd.mp ((mem_filter.mp hpo).2 x (by simpa [s] using hx))
  have hoa := ho a ha
  have hlEven : Even (a - m + 1) := by
    rw [Nat.even_iff] at hme ⊢
    rw [Nat.odd_iff] at hoa
    omega
  let l := a - m + 1
  have hml : m + l - 1 = a := by dsimp [l, a]; omega
  let u := s.filter (a < ·)
  let b := s.filter (fun x => m ≤ x ∧ x < a)
  let c := s.filter (· < m)
  have hdu : u.card = d := by dsimp [u] at ⊢; omega
  have hecol : s.filter (m ≤ ·) = (u ∪ {a}) ∪ b := by
    ext x
    simp only [mem_filter, mem_union, mem_singleton, u, b]
    by_cases h : x = a
    · subst x
      simp [ha, hma]
    · constructor
      · rintro ⟨hx, hxm⟩
        by_cases hxa : x < a
        · exact Or.inr ⟨hx, hxm, hxa⟩
        · exact Or.inl (Or.inl ⟨hx, by omega⟩)
      · rintro ((⟨hx, hax⟩ | hxa) | ⟨hx, hxm, _⟩)
        · exact ⟨hx, by omega⟩
        · exact (h hxa).elim
        · exact ⟨hx, hxm⟩
  have huA : Disjoint u {a} := by simp [u, disjoint_singleton_right]
  have hub : Disjoint (u ∪ {a}) b := by
    apply disjoint_left.mpr
    intro x hx hxb
    obtain ⟨_, _, hxa⟩ := mem_filter.mp hxb
    rcases mem_union.mp hx with hxu | hxa'
    · have hax := (mem_filter.mp hxu).2
      omega
    · have := mem_singleton.mp hxa'
      omega
  have hcol : partitionColLen p m = u.card + 1 + b.card := by
    unfold partitionColLen
    rw [hs, ← filter_val]
    change (s.filter (m ≤ ·)).card = _
    rw [hecol, card_union_of_disjoint hub, card_union_of_disjoint huA, card_singleton]
  have hlen : (a : ℤ) + (u.card + 1 + b.card : ℕ) - r - m + 1 = k := by
    simpa only [partitionHookLength, hcol] using hhook
  have hbc : b.card = k - l := by
    dsimp only [l]
    omega
  have hlk : l ≤ k := by
    dsimp only [l]
    omega
  have hlpos : 1 ≤ l := by dsimp [l, a]; omega
  have hmlOdd : Odd (m + l + 1) := by
    rw [Nat.odd_iff] at hoa ⊢
    omega
  have hmOdd : Odd (m + 1) := by rw [Nat.even_iff] at hme; rw [Nat.odd_iff]; omega
  have hu : u ∈ ((range (n + d)).map (stride (m + l + 1))).powersetCard d := by
    refine mem_powersetCard.mpr ⟨?_, hdu⟩
    intro x hx
    obtain ⟨hxs, hax⟩ := mem_filter.mp hx
    have hxn : x ≤ n := p.le_of_mem_parts (by simpa [s] using hxs)
    have hox := ho x hxs
    rw [Nat.odd_iff] at hox hmlOdd
    refine mem_map.mpr ⟨(x - (m + l + 1)) / 2, mem_range.mpr ?_, ?_⟩
    · omega
    · rw [stride_apply]
      omega
  have hb : b ∈ ((range ((l - 2) / 2)).map (stride (m + 1))).powersetCard (k - l) := by
    refine mem_powersetCard.mpr ⟨?_, hbc⟩
    intro x hx
    obtain ⟨hxs, hxm, hxa⟩ := mem_filter.mp hx
    have hox := ho x hxs
    rw [Nat.odd_iff] at hox hmOdd hoa
    refine mem_map.mpr ⟨(x - (m + 1)) / 2, mem_range.mpr ?_, ?_⟩
    · omega
    · rw [stride_apply]
      omega
  have hc : c ∈ ((range (m / 2)).map (stride 1)).powerset := by
    apply mem_powerset.mpr
    intro x hx
    obtain ⟨hxs, hxm⟩ := mem_filter.mp hx
    have hox := ho x hxs
    rw [Nat.odd_iff] at hox
    refine mem_map.mpr ⟨(x - 1) / 2, mem_range.mpr ?_, ?_⟩
    · omega
    · rw [stride_apply]
      omega
  have hlower : (2 * k + 2) / 3 ≤ l := by
    have hcard := card_le_card (mem_powersetCard.mp hb).1
    rw [hbc, card_map, card_range] at hcard
    omega
  refine ⟨⟨l, u, b, c⟩, mem_shapes.mpr
    ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hlower, hlk⟩, hlEven⟩, hu, hb, hc⟩, ?_⟩
  have he : (u ∪ {m + l - 1} ∪ b ∪ c) = s := by
    ext x
    simp only [hml, u, b, c, mem_union, mem_singleton, mem_filter]
    by_cases hxs : x ∈ s
    · simp only [hxs, true_and, iff_true]
      omega
    · simp only [hxs, false_and, false_or, or_false, iff_false]
      intro hxa
      exact hxs (hxa ▸ ha)
  rw [he]
  exact hs


private theorem shapes_inj {n m k d : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (t t' : Σ _ : ℕ, Finset ℕ × Finset ℕ × Finset ℕ) (ht : t ∈ shapes n m k d)
    (ht' : t' ∈ shapes n m k d)
    (he : (t.2.1 ∪ {m + t.1 - 1} ∪ t.2.2.1 ∪ t.2.2.2) =
      (t'.2.1 ∪ {m + t'.1 - 1} ∪ t'.2.2.1 ∪ t'.2.2.2)) : t = t' := by
  let N := ∑ x ∈ (t.2.1 ∪ {m + t.1 - 1} ∪ t.2.2.1 ∪ t.2.2.2), x
  let p : N.Partition := ⟨(t.2.1 ∪ {m + t.1 - 1} ∪ t.2.2.1 ∪ t.2.2.2).val,
    fun hx => parts_pos hm hk t ht _ hx, by simp only [sum_val, id, N]⟩
  have hp' : p.parts = (t'.2.1 ∪ {m + t'.1 - 1} ∪ t'.2.2.1 ∪ t'.2.2.2).val := congrArg Finset.val he
  have hrow := (shape_rows hm hk t ht p rfl).1
  have hrow' := (shape_rows hm hk t' ht' p hp').1
  have htpos := (shape_bounds hm hk t ht).1
  have htpos' := (shape_bounds hm hk t' ht').1
  have ell : t.1 = t'.1 := by omega
  have eu : t.2.1 = t'.2.1 := by
    calc
      _ = (t.2.1 ∪ {m + t.1 - 1} ∪ t.2.2.1 ∪ t.2.2.2).filter (m + t.1 - 1 < ·) :=
        (parts_filters hm hk t ht).1.symm
      _ = (t'.2.1 ∪ {m + t'.1 - 1} ∪ t'.2.2.1 ∪ t'.2.2.2).filter (m + t.1 - 1 < ·) :=
        congrArg (filter (m + t.1 - 1 < ·)) he
      _ = _ := by rw [ell, (parts_filters hm hk t' ht').1]
  have eb : t.2.2.1 = t'.2.2.1 := by
    calc
      _ = (t.2.1 ∪ {m + t.1 - 1} ∪ t.2.2.1 ∪ t.2.2.2).filter (fun x => m ≤ x ∧ x < m + t.1 - 1) :=
        (parts_filters hm hk t ht).2.1.symm
      _ = (t'.2.1 ∪ {m + t'.1 - 1} ∪ t'.2.2.1 ∪ t'.2.2.2).filter
        (fun x => m ≤ x ∧ x < m + t.1 - 1) :=
        congrArg (filter (fun x => m ≤ x ∧ x < m + t.1 - 1)) he
      _ = _ := by rw [ell, (parts_filters hm hk t' ht').2.1]
  have ec : t.2.2.2 = t'.2.2.2 := by
    simpa only [(parts_filters hm hk t ht).2.2, (parts_filters hm hk t' ht').2.2]
      using congrArg (filter (· < m)) he
  obtain ⟨l, u, b, c⟩ := t
  obtain ⟨l', u', b', c'⟩ := t'
  dsimp at ell eu eb ec
  subst l' u' b' c'
  rfl

private theorem count_shapes (n m k d : ℕ) (h : ℤ) (hm : 1 ≤ m) (hme : Even m)
    (hk : 1 ≤ k) (hd : (d : ℤ) = k - h - 1) :
    ((qualifying n m k h).card : ℚ) =
      coeff n (∑ t ∈ shapes n m k d, (X : ℚ⟦X⟧) ^
        (∑ x ∈ (t.2.1 ∪ {m + t.1 - 1} ∪ t.2.2.1 ∪ t.2.2.2), x)) := by
  let s :=
    (shapes n m k d).filter (fun t => (∑ x ∈ (t.2.1 ∪ {m + t.1 - 1} ∪ t.2.2.1 ∪ t.2.2.2), x) = n)
  let assemble (t : Σ _ : ℕ, Finset ℕ × Finset ℕ × Finset ℕ) (ht : t ∈ s) : n.Partition :=
    ⟨(t.2.1 ∪ {m + t.1 - 1} ∪ t.2.2.1 ∪ t.2.2.2).val,
      fun hx => parts_pos hm hk t (mem_filter.mp ht).1 _ hx,
      by simpa only [sum_val, id] using (mem_filter.mp ht).2⟩
  have he : s.card = (qualifying n m k h).card := by
    apply card_bij assemble
    · intro t ht
      exact shape_qualifies hm hme hk hd t (mem_filter.mp ht).1 (assemble t ht) rfl
    · intro t ht t' ht' h
      apply shapes_inj hm hk t t' (mem_filter.mp ht).1 (mem_filter.mp ht').1
      exact Finset.val_injective (congrArg Nat.Partition.parts h)
    · intro p hp
      obtain ⟨t, ht, hparts⟩ := exists_shape hm hme hd p hp
      have htn : ∑ x ∈ (t.2.1 ∪ {m + t.1 - 1} ∪ t.2.2.1 ∪ t.2.2.2), x = n := by
        simpa only [hparts, sum_val, id] using p.parts_sum
      refine ⟨t, mem_filter.mpr ⟨ht, htn⟩, ?_⟩
      exact Nat.Partition.ext hparts.symm
  rw [← he, map_sum]
  simpa only [coeff_X_pow, s, eq_comm] using
    (sum_boole (R := ℚ)
      (fun t : Σ _ : ℕ, Finset ℕ × Finset ℕ × Finset ℕ =>
        (∑ x ∈ (t.2.1 ∪ {m + t.1 - 1} ∪ t.2.2.1 ∪ t.2.2.2), x) = n)
      (shapes n m k d)).symm

private theorem weighted_short_odds (m : ℕ) :
    ∑ c ∈ ((range (m / 2)).map (stride 1)).powerset,
      (X : ℚ⟦X⟧) ^ (∑ x ∈ c, x) =
      ∏ i ∈ range (m / 2), (1 + (X : ℚ⟦X⟧) ^ (2 * i + 1)) := by
  calc
    _ = ∑ c ∈ ((range (m / 2)).map (stride 1)).powerset,
          ∏ x ∈ c, (X : ℚ⟦X⟧) ^ x := by
      apply sum_congr rfl
      intro c _
      exact (prod_pow_eq_pow_sum c id (X : ℚ⟦X⟧)).symm
    _ = ∏ i ∈ (range (m / 2)).map (stride 1), (1 + (X : ℚ⟦X⟧) ^ i) :=
      (prod_one_add _).symm
    _ = _ := by simp only [prod_map, stride_apply, Nat.add_comm 1]

private theorem weighted_shapes (n m k d : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∑ t ∈ shapes n m k d, (X : ℚ⟦X⟧) ^ (∑ x ∈ (t.2.1 ∪ {m + t.1 - 1} ∪ t.2.2.1 ∪ t.2.2.2), x) =
      ∑ l ∈ (Icc ((2 * k + 2) / 3) k).filter Even,
        X ^ (m + l - 1 + d * (m + l + 1) + (k - l) * (m + 1) +
            2 * d.choose 2 + 2 * (k - l).choose 2) *
          (∏ i ∈ range (m / 2), (1 + (X : ℚ⟦X⟧) ^ (2 * i + 1))) *
          gaussBinom (X ^ 2) (n + d) d * gaussBinom (X ^ 2) ((l - 2) / 2) (k - l) := by
  unfold shapes
  rw [← sum_sigma' _ _ (fun (l : ℕ) (ubc : Finset ℕ × Finset ℕ × Finset ℕ) =>
    (X : ℚ⟦X⟧) ^ (∑ x ∈ (ubc.1 ∪ {m + l - 1} ∪ ubc.2.1 ∪ ubc.2.2), x))]
  apply sum_congr rfl
  intro l hl
  rw [sum_product]
  simp only [sum_product]
  calc
    _ = (∑ u ∈ ((range (n + d)).map (stride (m + l + 1))).powersetCard d,
          (X : ℚ⟦X⟧) ^ (∑ x ∈ u, x)) * X ^ (m + l - 1) *
        (∑ b ∈ ((range ((l - 2) / 2)).map (stride (m + 1))).powersetCard (k - l),
          X ^ (∑ x ∈ b, x)) *
        (∑ c ∈ ((range (m / 2)).map (stride 1)).powerset, X ^ (∑ x ∈ c, x)) := by
      simp only [sum_mul]
      simp only [mul_sum]
      simp only [sum_mul]
      apply sum_congr rfl
      intro u hu
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro b hb
      apply sum_congr rfl
      intro c hc
      obtain ⟨h1, h2, h3⟩ := shape_separated hm hk
        ⟨l, u, b, c⟩ (mem_shapes.mpr ⟨hl, hu, hb, hc⟩)
      rw [sum_union h3, sum_union h2, sum_union h1, sum_singleton]
      simp only [pow_add]
    _ = _ := by
      rw [weighted_stride, weighted_stride, weighted_short_odds]
      simp only [pow_add]
      ring

@[expose] public section

open PowerSeries MathlibExt

/-- **Fixed column hooks of size $k$ in odd distinct partitions, even column.** Let $n$, $m$ and
$k \ge 1$ be natural numbers with $m \ge 1$ even, and let $h < k$ be an integer.
For a partition $\lambda$, write $\lambda_r$ for its $r$-th largest part ($0$ if it has fewer
than $r$ parts), $\lambda'_m$ for the number of its parts that are at least $m$, and
$h_{r,m}(\lambda) = \lambda_r + \lambda'_m - r - m + 1$ for the hook length of the square $(r, m)$.
The partition $\lambda$ has an $h$-fixed hook in column $m$ at row $r$ when $r \ge 1$,
$m \le \lambda_r$ and $h_{r,m}(\lambda) = r + h$.
The number of partitions $\lambda$ of $n$ into distinct odd parts that have an $h$-fixed hook in
column $m$ at some row $r \le n$ with $h_{r,m}(\lambda) = k$ equals the coefficient of $q^n$ in
$$
\sum_{l} q^{k - l + (m-1)(2k-h-l) + k + l(k-h-1) + 2\binom{k-h}{2} + 2\binom{k-l}{2}}
\frac{(-q;q^2)_{m/2}}{(q^2;q^2)_{k-h-1}} \binom{k - l + (3l-2k-2)/2}{k-l}_{q^2},
$$
the sum running over the even $l$ with $\lceil 2k/3 \rceil \le l \le k$, where
$(q^2;q^2)_j = \prod_{i=1}^{j} (1 - q^{2i})$, $(-q;q^2)_j = \prod_{i=0}^{j-1} (1 + q^{2i+1})$
and $\binom{a}{b}_{q^2}$ is the Gaussian binomial coefficient in $q^2$.

On the range of summation the top index $k - l + (3l-2k-2)/2 = (l-2)/2$ is a nonnegative
integer. Only even $m$ is stated: for odd $m$ the source prints the top index
$k - l + (3l-2k)/2$ over odd $l$, which is not an integer.

Source: Philip Cuthbertson, *Fixed Hooks in Arbitrary Columns of Partitions*, INTEGERS 25
(2025), Article A28, Theorem 14 (`integers-2025-A28-thm-14`), even `m`. -/
public theorem fixedColumnHook_hook_oddDistinct_genFun_even (n m k : ℕ) (h : ℤ)
    (hm : 1 ≤ m) (hme : Even m) (hk : 1 ≤ k) (hh : h < k) :
    (((Nat.Partition.odds n ∩ Nat.Partition.distincts n).filter (fun p =>
        ((Finset.Icc 1 n).filter (fun s =>
          IsFixedColumnHook p m s h ∧ partitionHookLength p s m = k)).Nonempty)).card : ℚ) =
      coeff n (∑ l ∈ (Finset.Icc ((2 * k + 2) / 3) k).filter Even,
        X ^ ((k : ℤ) - l + (m - 1) * (2 * k - h - l) + k + l * (k - h - 1) +
            2 * (((k : ℤ) - h).toNat.choose 2 : ℕ) + 2 * ((k - l).choose 2 : ℕ)).toNat *
          (∏ i ∈ Finset.range (m / 2), (1 + (X : ℚ⟦X⟧) ^ (2 * i + 1))) *
          (qPochFin ((X : ℚ⟦X⟧) ^ 2) ((k : ℤ) - h - 1).toNat)⁻¹ *
          gaussBinom (X ^ 2) ((k : ℤ) - l + (3 * l - 2 * k - 2) / 2).toNat (k - l))
    := by
  let d := ((k : ℤ) - h - 1).toNat
  have hd : (d : ℤ) = k - h - 1 := Int.toNat_of_nonneg (by omega)
  change ((qualifying n m k h).card : ℚ) = _
  rw [count_shapes n m k d h hm hme hk hd, weighted_shapes n m k d hm hk,
    map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro l hl
  obtain ⟨hll, hle⟩ := Finset.mem_filter.mp hl
  obtain ⟨hlow, hlk⟩ := Finset.mem_Icc.mp hll
  have hlpos : 1 ≤ l := by omega
  rw [even_hook_exponent m k d l h hm hd hlpos hlk, even_hook_top k l hle hlpos]
  rw [mul_right_comm _ (gaussBinom (X ^ 2) (n + d) d),
    mul_right_comm _ ((qPochFin (X ^ 2) d)⁻¹)]
  exact coeff_gauss_even n d
    (X ^ (m + l - 1 + d * (m + l + 1) + (k - l) * (m + 1) +
        2 * d.choose 2 + 2 * (k - l).choose 2) *
      (∏ i ∈ Finset.range (m / 2), (1 + (X : ℚ⟦X⟧) ^ (2 * i + 1))) *
      gaussBinom (X ^ 2) ((l - 2) / 2) (k - l))

end

end MetaMathlibExt
