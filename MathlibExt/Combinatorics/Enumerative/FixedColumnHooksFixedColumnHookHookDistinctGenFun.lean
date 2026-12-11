/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FixedColumnHooks


/-!
# Fixed column hooks of prescribed size in distinct partitions

The generating function follows from a bijection with subsets above and below the hook,
and a subset of the parts shorter than the column index. Weighted subset sums give
Gaussian binomial coefficients, and factors of degree greater than the requested
coefficient can be discarded.

Source: Philip Cuthbertson, *Fixed Hooks in Arbitrary Columns of Partitions*, INTEGERS 25
(2025), Article A28, Theorem 13 (`integers-2025-A28-thm-13`).
-/

namespace MetaMathlibExt

namespace fixedColumnHook_hook_distinct_genFun

open Finset PowerSeries MathlibExt

private theorem sum_shift (a : ℕ) (s : Finset ℕ) :
    ∑ i ∈ s.map (addRightEmbedding a), i = (∑ i ∈ s, i) + s.card * a := by
  simp [sum_map, addRightEmbedding_apply, sum_add_distrib]

private theorem weighted_shift {R : Type*} [CommSemiring R] (q : R) (a b : ℕ)
    (s : Finset ℕ) :
    ∑ t ∈ (s.map (addRightEmbedding a)).powersetCard b, q ^ (∑ i ∈ t, i) =
      q ^ (b * a) * ∑ t ∈ s.powersetCard b, q ^ (∑ i ∈ t, i) := by
  rw [powersetCard_map, sum_map, mul_sum]
  apply sum_congr rfl
  intro t ht
  change q ^ (∑ i ∈ t.map (addRightEmbedding a), i) = _
  rw [sum_shift, (mem_powersetCard.mp ht).2, pow_add, mul_comm]

private theorem weighted_subsets {R : Type*} [CommSemiring R] (q : R) (n b : ℕ) :
    ∑ t ∈ (range n).powersetCard b, q ^ (∑ i ∈ t, i) =
      q ^ (b.choose 2) * gaussBinom q n b := by
  induction n generalizing b with
  | zero =>
    cases b with
    | zero => simp
    | succ b => rw [powersetCard_eq_empty.mpr (by simp)]; simp
  | succ n ih =>
    cases b with
    | zero => simp
    | succ b =>
      have hzero : 0 ∉ (range n).map (addRightEmbedding 1) := by simp [addRightEmbedding_apply]
      rw (transparency := .default)
        [Finset.range_add_one', powersetCard_succ_insert hzero, sum_union]
      · rw [sum_image]
        · have hinsert : ∑ t ∈ ((range n).map (addRightEmbedding 1)).powersetCard b,
              q ^ (∑ i ∈ insert 0 t, i) =
              ∑ t ∈ ((range n).map (addRightEmbedding 1)).powersetCard b,
                q ^ (∑ i ∈ t, i) := by
            apply sum_congr rfl
            intro t ht
            rw [sum_insert (fun h => hzero ((mem_powersetCard.mp ht).1 h)), zero_add]
          rw [hinsert, weighted_shift, weighted_shift, ih, ih, gaussBinom_succ_succ]
          simp only [Nat.mul_one, Nat.succ_eq_add_one, Nat.choose_succ_succ,
            Nat.choose_one_right, mul_add, pow_add, pow_succ]
          ring
        · intro s hs t ht h
          have hs0 : 0 ∉ s := fun h => hzero ((mem_powersetCard.mp hs).1 h)
          have ht0 : 0 ∉ t := fun h => hzero ((mem_powersetCard.mp ht).1 h)
          simpa [hs0, ht0] using congrArg (erase · 0) h
      · apply disjoint_left.mpr
        intro t ht ht'
        obtain ⟨s, _, rfl⟩ := mem_image.mp ht'
        exact hzero ((mem_powersetCard.mp ht).1 (mem_insert_self 0 s))


private theorem coeff_tail (n r : ℕ) (f : ℚ⟦X⟧) :
    coeff n (f * ∏ i ∈ range r, (1 - X ^ (n + 1 + i))) = coeff n f := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [prod_range_succ, ← mul_assoc, mul_sub, mul_one, map_sub,
      coeff_mul_X_pow']
    simp [show ¬ n + 1 + r ≤ n by omega, ih]

private theorem gauss_times_poch (n r : ℕ) :
    gaussBinom (X : ℚ⟦X⟧) (n + r) r * qPochFin X r =
      ∏ i ∈ range r, (1 - X ^ (n + 1 + i)) := by
  have h := gaussBinom_mul_qPochFin_mul_qPochFin (X : ℚ⟦X⟧) (n + r) r (by omega)
  have hn : IsUnit (qPochFin (X : ℚ⟦X⟧) n) := by
    exact PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [qPochFin, map_prod])
  apply hn.mul_right_cancel
  rw [Nat.add_sub_cancel] at h
  rw [h, qPochFin, prod_range_add]
  simp [qPochFin, Nat.add_assoc, Nat.add_comm 1, mul_comm]

private theorem coeff_weighted_gauss (n r : ℕ) (f : ℚ⟦X⟧) :
    coeff n (f * gaussBinom X (n + r) r) =
      coeff n (f * (qPochFin X r)⁻¹) := by
  have hp : constantCoeff (qPochFin (X : ℚ⟦X⟧) r) = 1 := by
    simp [qPochFin, map_prod]
  have he : gaussBinom (X : ℚ⟦X⟧) (n + r) r =
      (qPochFin X r)⁻¹ * ∏ i ∈ range r, (1 - X ^ (n + 1 + i)) := by
    rw [mul_comm ((qPochFin X r)⁻¹)]
    exact (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [hp])).mpr (gauss_times_poch n r)
  rw [he, ← mul_assoc, coeff_tail]


private theorem row_of_rank {n a : ℕ} (p : n.Partition) (s : Finset ℕ)
    (hp : p.parts = s.val) (ha : a ∈ s) :
    partitionRowLen p ((s.filter (a < ·)).card + 1) = a := by
  have han : a ≤ n := Nat.Partition.le_of_mem_parts (p := p) (by simpa [hp] using ha)
  have hapos : 1 ≤ a := p.parts_pos (by simpa [hp] using ha)
  have hcol (j : ℕ) : partitionColLen p j = (s.filter (j ≤ ·)).card := by
    simp [partitionColLen, hp, ← filter_val]
  have hrank : s.filter (a ≤ ·) = insert a (s.filter (a < ·)) := by
    ext j
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨hj, haj⟩
      by_cases h : j = a
      · exact Or.inl h
      · exact Or.inr ⟨hj, by omega⟩
    · rintro (rfl | ⟨hj, haj⟩)
      · exact ⟨ha, le_rfl⟩
      · exact ⟨hj, haj.le⟩
  have he : (Icc 1 n).filter (fun j => (s.filter (a < ·)).card + 1 ≤
      partitionColLen p j) = Icc 1 a := by
    ext j
    simp only [mem_filter, mem_Icc, hcol]
    constructor
    · rintro ⟨⟨hj, _⟩, hcard⟩
      refine ⟨hj, ?_⟩
      by_contra! haj
      have hsub : s.filter (j ≤ ·) ⊆ s.filter (a < ·) := by
        intro x hx
        obtain ⟨hs, hx⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hs, lt_of_lt_of_le haj hx⟩
      have := card_le_card hsub
      omega
    · rintro ⟨hj, hja⟩
      refine ⟨⟨hj, hja.trans han⟩, ?_⟩
      have hsub : s.filter (a ≤ ·) ⊆ s.filter (j ≤ ·) := by
        intro x hx
        obtain ⟨hs, hx⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hs, hja.trans hx⟩
      have hcard := card_le_card hsub
      rw [hrank, card_insert_of_notMem (by simp)] at hcard
      exact hcard
  rw [partitionRowLen, he, Nat.card_Icc]
  omega

private theorem rank_exists (s : Finset ℕ) (r : ℕ) (hr : 1 ≤ r) (hrs : r ≤ s.card) :
    ∃ a ∈ s, (s.filter (a < ·)).card + 1 = r := by
  let j : Fin s.card := ⟨s.card - r, by omega⟩
  let f := s.orderEmbOfFin rfl
  refine ⟨f j, s.orderEmbOfFin_mem rfl j, ?_⟩
  have he : s.filter (f j < ·) =
      ((univ : Finset (Fin s.card)).filter (fun i => j < i)).map f.toEmbedding := by
    calc
      _ = ((univ : Finset (Fin s.card)).map f.toEmbedding).filter (f j < ·) :=
        congrArg (fun t : Finset ℕ => t.filter (f j < ·)) (s.map_orderEmbOfFin_univ rfl).symm
      _ = _ := by
        rw [filter_map]
        congr 1
        ext i
        simp [f]
  rw [he, card_map]
  have hle : (univ : Finset (Fin s.card)).filter (fun i => ¬ j < i) =
      univ.filter (fun i => i.val < j.val + 1) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, Fin.lt_def]
    omega
  have hcard := card_filter_add_card_filter_not (s := univ)
    (fun i : Fin s.card => j < i)
  rw [hle, Fin.card_filter_val_lt, card_univ, Fintype.card_fin] at hcard
  dsimp [j] at hcard ⊢
  omega

private theorem row_rank {n r : ℕ} (p : n.Partition) (s : Finset ℕ)
    (hp : p.parts = s.val) (hr : 1 ≤ r) (hpos : 1 ≤ partitionRowLen p r) :
    partitionRowLen p r ∈ s ∧ (s.filter (partitionRowLen p r < ·)).card + 1 = r := by
  have hrs : r ≤ s.card := by
    by_contra! h
    have he : (Icc 1 n).filter (fun j => r ≤ partitionColLen p j) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro j _ hj
      have hc : partitionColLen p j ≤ s.card := by
        simpa [partitionColLen, hp, ← filter_val] using (card_filter_le s (j ≤ ·))
      omega
    simp [partitionRowLen, he] at hpos
  obtain ⟨a, ha, har⟩ := rank_exists s r hr hrs
  have he := row_of_rank p s hp ha
  rw [har] at he
  simpa [he] using And.intro ha har

private abbrev Shape := Σ _ : ℕ, Finset ℕ × Finset ℕ × Finset ℕ

private def shapes (n m k d : ℕ) : Finset Shape :=
  (Icc ((k + 2) / 2) k).sigma fun l =>
    ((range (n + d)).map (addRightEmbedding (m + l))).powersetCard d ×ˢ
      (((range (l - 1)).map (addRightEmbedding m)).powersetCard (k - l) ×ˢ
        ((range (m - 1)).map (addRightEmbedding 1)).powerset)

private def parts (m : ℕ) (t : Shape) : Finset ℕ :=
  ((t.2.1 ∪ {m + t.1 - 1}) ∪ t.2.2.1) ∪ t.2.2.2

private theorem mem_shapes {n m k d l : ℕ} {u b c : Finset ℕ} :
    (⟨l, u, b, c⟩ : Shape) ∈ shapes n m k d ↔
      l ∈ Icc ((k + 2) / 2) k ∧
      u ∈ ((range (n + d)).map (addRightEmbedding (m + l))).powersetCard d ∧
      b ∈ ((range (l - 1)).map (addRightEmbedding m)).powersetCard (k - l) ∧
      c ∈ ((range (m - 1)).map (addRightEmbedding 1)).powerset := by
  simp [shapes, and_assoc]

private theorem shape_bounds {n m k d : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (t : Shape) (ht : t ∈ shapes n m k d) :
    1 ≤ t.1 ∧ t.1 ≤ k ∧
      (∀ x ∈ t.2.1, m + t.1 ≤ x) ∧
      (∀ x ∈ t.2.2.1, m ≤ x ∧ x < m + t.1 - 1) ∧
      (∀ x ∈ t.2.2.2, 1 ≤ x ∧ x < m) := by
  obtain ⟨l, u, b, c⟩ := t
  obtain ⟨hl, hu, hb, hc⟩ := mem_shapes.mp ht
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hl
  change 1 ≤ l ∧ l ≤ k ∧ (∀ x ∈ u, m + l ≤ x) ∧
    (∀ x ∈ b, m ≤ x ∧ x < m + l - 1) ∧ (∀ x ∈ c, 1 ≤ x ∧ x < m)
  refine ⟨by omega, hhi, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp ((mem_powersetCard.mp hu).1 hx)
    simp only [addRightEmbedding_apply]
    omega
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_map.mp ((mem_powersetCard.mp hb).1 hx)
    have hi' := mem_range.mp hi
    simp only [addRightEmbedding_apply]
    constructor <;> omega
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_map.mp ((mem_powerset.mp hc) hx)
    have hi' := mem_range.mp hi
    simp only [addRightEmbedding_apply]
    constructor <;> omega

private theorem shape_separated {n m k d : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (t : Shape) (ht : t ∈ shapes n m k d) :
    Disjoint t.2.1 {m + t.1 - 1} ∧
      Disjoint (t.2.1 ∪ {m + t.1 - 1}) t.2.2.1 ∧
      Disjoint ((t.2.1 ∪ {m + t.1 - 1}) ∪ t.2.2.1) t.2.2.2 := by
  obtain ⟨hl, _, hu, hb, hc⟩ := shape_bounds hm hk t ht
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

private theorem parts_sum {n m k d : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (t : Shape) (ht : t ∈ shapes n m k d) :
    ∑ x ∈ parts m t, x = (∑ x ∈ t.2.1, x) + (m + t.1 - 1) +
      (∑ x ∈ t.2.2.1, x) + (∑ x ∈ t.2.2.2, x) := by
  obtain ⟨h1, h2, h3⟩ := shape_separated hm hk t ht
  rw [parts, sum_union h3, sum_union h2, sum_union h1, sum_singleton]

private theorem parts_pos {n m k d : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (t : Shape) (ht : t ∈ shapes n m k d) : ∀ x ∈ parts m t, 1 ≤ x := by
  obtain ⟨hl, _, hu, hb, hc⟩ := shape_bounds hm hk t ht
  intro x hx
  simp only [parts, mem_union, mem_singleton] at hx
  rcases hx with ((hxu | rfl) | hxb) | hxc
  · have := hu x hxu
    omega
  · omega
  · exact hm.trans (hb x hxb).1
  · exact (hc x hxc).1

private theorem parts_filters {n m k d : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (t : Shape) (ht : t ∈ shapes n m k d) :
    (parts m t).filter (m + t.1 - 1 < ·) = t.2.1 ∧
      (parts m t).filter (fun x => m ≤ x ∧ x < m + t.1 - 1) = t.2.2.1 ∧
      (parts m t).filter (· < m) = t.2.2.2 := by
  obtain ⟨hl, _, hu, hb, hc⟩ := shape_bounds hm hk t ht
  refine ⟨?_, ?_, ?_⟩ <;> ext x <;>
    simp only [parts, mem_filter, mem_union, mem_singleton]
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
  (Nat.Partition.distincts n).filter fun p =>
    ((Icc 1 n).filter (fun s => IsFixedColumnHook p m s h ∧
      partitionHookLength p s m = k)).Nonempty

private theorem parts_col {n m k d : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (t : Shape) (ht : t ∈ shapes n m k d) :
    ((parts m t).filter (m ≤ ·)).card = d + 1 + (k - t.1) := by
  obtain ⟨hl, _, hu, hb, hc⟩ := shape_bounds hm hk t ht
  obtain ⟨_, htU, htB, _⟩ := mem_shapes.mp ht
  have he : (parts m t).filter (m ≤ ·) = (t.2.1 ∪ {m + t.1 - 1}) ∪ t.2.2.1 := by
    ext x
    simp only [parts, mem_filter, mem_union, mem_singleton]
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

private theorem shape_qualifies {n m k d : ℕ} {h : ℤ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hd : (d : ℤ) = k - h - 1) (t : Shape) (ht : t ∈ shapes n m k d)
    (p : n.Partition) (hp : p.parts = (parts m t).val) : p ∈ qualifying n m k h := by
  obtain ⟨hl, hlk, _, _, _⟩ := shape_bounds hm hk t ht
  obtain ⟨_, htU, _, _⟩ := mem_shapes.mp ht
  have hu := (mem_powersetCard.mp htU).2
  have ha : m + t.1 - 1 ∈ parts m t := by simp [parts]
  have hr := row_of_rank p (parts m t) hp ha
  rw [(parts_filters hm hk t ht).1, hu] at hr
  have hc : partitionColLen p m = d + 1 + (k - t.1) := by
    simpa [partitionColLen, hp, ← filter_val] using parts_col hm hk t ht
  have hn : d + 1 ≤ n := by
    have hsub : insert (m + t.1 - 1) t.2.1 ⊆ parts m t := by
      intro x hx
      simp only [parts, mem_union, mem_singleton]
      rcases mem_insert.mp hx with rfl | hx
      · exact Or.inl (Or.inl (Or.inr rfl))
      · exact Or.inl (Or.inl (Or.inl hx))
    have haU : m + t.1 - 1 ∉ t.2.1 := by
      have hdis := (shape_separated hm hk t ht).1
      exact fun hx => (disjoint_left.mp hdis hx (mem_singleton_self _))
    have hc' := card_le_card hsub
    rw [card_insert_of_notMem haU, hu] at hc'
    have hs : (parts m t).card ≤ ∑ x ∈ parts m t, x := by
      simpa using sum_le_sum (fun x hx => parts_pos hm hk t ht x hx)
    have hn' : (∑ x ∈ parts m t, x) = n := by simpa [hp] using p.parts_sum
    omega
  have hhook : partitionHookLength p (d + 1) m = k := by
    rw [partitionHookLength, hr, hc]
    omega
  simp only [qualifying, mem_filter, Nat.Partition.distincts, mem_univ, true_and]
  refine ⟨hp ▸ (parts m t).nodup,
    ⟨d + 1, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hn⟩, ?_⟩⟩⟩
  refine ⟨⟨by omega, hm, by omega, ?_⟩, hhook⟩
  rw [hhook]
  omega

private theorem split_parts (s : Finset ℕ) (m a : ℕ) (ha : a ∈ s) (hma : m ≤ a) :
    parts m ⟨a - m + 1, s.filter (a < ·),
      s.filter (fun x => m ≤ x ∧ x < a), s.filter (· < m)⟩ = s := by
  have he : m + (a - m + 1) - 1 = a := by omega
  ext x
  simp only [parts, he, mem_union, mem_singleton, mem_filter]
  by_cases h : x = a
  · subst x
    simp [ha]
  · constructor
    · rintro (((⟨hx, _⟩ | hxa) | ⟨hx, _⟩) | ⟨hx, _⟩)
      · exact hx
      · exact (h hxa).elim
      · exact hx
      · exact hx
    · intro hx
      by_cases hxm : x < m
      · exact Or.inr ⟨hx, hxm⟩
      · by_cases hxa : x < a
        · exact Or.inl (Or.inr ⟨hx, by omega, hxa⟩)
        · exact Or.inl (Or.inl (Or.inl ⟨hx, by omega⟩))

private theorem exists_shape {n m k d : ℕ} {h : ℤ} (hm : 1 ≤ m)
    (hd : (d : ℤ) = k - h - 1) (p : n.Partition) (hp : p ∈ qualifying n m k h) :
    ∃ t ∈ shapes n m k d, p.parts = (parts m t).val := by
  obtain ⟨hpd, r, hr⟩ := mem_filter.mp hp
  have hnodup : p.parts.Nodup := (mem_filter.mp hpd).2
  obtain ⟨hrn, hf, hhook⟩ := mem_filter.mp hr
  obtain ⟨hrpos, _, hma, hfix⟩ := hf
  let s := p.parts.toFinset
  have hs : p.parts = s.val := (Multiset.dedup_eq_self.mpr hnodup).symm
  let a := partitionRowLen p r
  change m ≤ a at hma
  have hre : r = d + 1 := by omega
  have ha : a ∈ s := (row_rank p s hs hrpos (hm.trans hma)).1
  have har : (s.filter (a < ·)).card + 1 = r := (row_rank p s hs hrpos (hm.trans hma)).2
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
  have hu : u ∈ ((range (n + d)).map (addRightEmbedding (m + l))).powersetCard d := by
    refine mem_powersetCard.mpr ⟨?_, hdu⟩
    intro x hx
    obtain ⟨hxs, hax⟩ := mem_filter.mp hx
    have hxn : x ≤ n := Nat.Partition.le_of_mem_parts (p := p) (by simpa [s] using hxs)
    refine mem_map.mpr ⟨x - (m + l), mem_range.mpr ?_, ?_⟩
    · omega
    · simp only [addRightEmbedding_apply]
      omega
  have hb : b ∈ ((range (l - 1)).map (addRightEmbedding m)).powersetCard (k - l) := by
    refine mem_powersetCard.mpr ⟨?_, hbc⟩
    intro x hx
    obtain ⟨_, hxm, hxa⟩ := mem_filter.mp hx
    refine mem_map.mpr ⟨x - m, mem_range.mpr ?_, ?_⟩
    · omega
    · simp only [addRightEmbedding_apply]
      omega
  have hc : c ∈ ((range (m - 1)).map (addRightEmbedding 1)).powerset := by
    apply mem_powerset.mpr
    intro x hx
    obtain ⟨hxs, hxm⟩ := mem_filter.mp hx
    have hxpos : 1 ≤ x := p.parts_pos (by simpa [s] using hxs)
    refine mem_map.mpr ⟨x - 1, mem_range.mpr ?_, ?_⟩
    · omega
    · simp only [addRightEmbedding_apply]
      omega
  have hlower : (k + 2) / 2 ≤ l := by
    have hcard := card_le_card (mem_powersetCard.mp hb).1
    rw [hbc, card_map, card_range] at hcard
    omega
  refine ⟨⟨l, u, b, c⟩, mem_shapes.mpr ⟨mem_Icc.mpr ⟨hlower, hlk⟩, hu, hb, hc⟩, ?_⟩
  have he := split_parts s m a ha hma
  dsimp [l, u, b, c] at ⊢
  rw [he]
  exact hs

private theorem ranks_differ (s : Finset ℕ) (a b : ℕ) (hb : b ∈ s) (hab : a < b) :
    (s.filter (b < ·)).card < (s.filter (a < ·)).card := by
  apply card_lt_card
  apply ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨hxs, hbx⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hxs, hab.trans hbx⟩
  · intro he
    have h := congrArg (fun t : Finset ℕ => b ∈ t) he
    simp [hb, hab] at h

private theorem rank_inj (s : Finset ℕ) (a b : ℕ) (ha : a ∈ s) (hb : b ∈ s)
    (hc : (s.filter (a < ·)).card = (s.filter (b < ·)).card) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · have := ranks_differ s a b hb hab
    omega
  · exact hab
  · have := ranks_differ s b a ha hab
    omega

private theorem shapes_inj {n m k d : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (t t' : Shape) (ht : t ∈ shapes n m k d) (ht' : t' ∈ shapes n m k d)
    (he : parts m t = parts m t') : t = t' := by
  obtain ⟨_, htU, _, _⟩ := mem_shapes.mp ht
  obtain ⟨_, htU', _, _⟩ := mem_shapes.mp ht'
  have ha : m + t.1 - 1 ∈ parts m t := by simp [parts]
  have hb : m + t'.1 - 1 ∈ parts m t := by rw [he]; simp [parts]
  have hc : ((parts m t).filter (m + t.1 - 1 < ·)).card =
      ((parts m t).filter (m + t'.1 - 1 < ·)).card := by
    rw [(parts_filters hm hk t ht).1, (mem_powersetCard.mp htU).2,
      he, (parts_filters hm hk t' ht').1, (mem_powersetCard.mp htU').2]
  have hab := rank_inj (parts m t) _ _ ha hb hc
  have hl := (shape_bounds hm hk t ht).1
  have hl' := (shape_bounds hm hk t' ht').1
  have ell : t.1 = t'.1 := by omega
  have eu : t.2.1 = t'.2.1 := by
    calc
      _ = (parts m t).filter (m + t.1 - 1 < ·) := (parts_filters hm hk t ht).1.symm
      _ = (parts m t').filter (m + t.1 - 1 < ·) := congrArg (filter (m + t.1 - 1 < ·)) he
      _ = _ := by rw [ell, (parts_filters hm hk t' ht').1]
  have eb : t.2.2.1 = t'.2.2.1 := by
    calc
      _ = (parts m t).filter (fun x => m ≤ x ∧ x < m + t.1 - 1) :=
        (parts_filters hm hk t ht).2.1.symm
      _ = (parts m t').filter (fun x => m ≤ x ∧ x < m + t.1 - 1) :=
        congrArg (filter (fun x => m ≤ x ∧ x < m + t.1 - 1)) he
      _ = _ := by rw [ell, (parts_filters hm hk t' ht').2.1]
  have ec : t.2.2.2 = t'.2.2.2 := by
    simpa only [(parts_filters hm hk t ht).2.2,
      (parts_filters hm hk t' ht').2.2] using congrArg (filter (· < m)) he
  obtain ⟨l, u, b, c⟩ := t
  obtain ⟨l', u', b', c'⟩ := t'
  dsimp at ell eu eb ec
  subst l' u' b' c'
  rfl

private theorem count_shapes (n m k d : ℕ) (h : ℤ) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hd : (d : ℤ) = k - h - 1) :
    ((qualifying n m k h).card : ℚ) =
      coeff n (∑ t ∈ shapes n m k d, (X : ℚ⟦X⟧) ^ (∑ x ∈ parts m t, x)) := by
  let s := (shapes n m k d).filter (fun t => (∑ x ∈ parts m t, x) = n)
  let assemble (t : Shape) (ht : t ∈ s) : n.Partition :=
    ⟨(parts m t).val, fun hx => parts_pos hm hk t (mem_filter.mp ht).1 _ hx,
      by simpa using (mem_filter.mp ht).2⟩
  have he : s.card = (qualifying n m k h).card := by
    apply card_bij assemble
    · intro t ht
      exact shape_qualifies hm hk hd t (mem_filter.mp ht).1 (assemble t ht) rfl
    · intro t ht t' ht' h
      apply shapes_inj hm hk t t' (mem_filter.mp ht).1 (mem_filter.mp ht').1
      exact Finset.val_injective (congrArg Nat.Partition.parts h)
    · intro p hp
      obtain ⟨t, ht, hparts⟩ := exists_shape hm hd p hp
      have htn : ∑ x ∈ parts m t, x = n := by simpa [hparts] using p.parts_sum
      refine ⟨t, mem_filter.mpr ⟨ht, htn⟩, ?_⟩
      exact Nat.Partition.ext hparts.symm
  rw [← he, map_sum]
  simpa only [coeff_X_pow, s, eq_comm] using
    (sum_boole (R := ℚ) (fun t : Shape => (∑ x ∈ parts m t, x) = n) (shapes n m k d)).symm

private theorem weighted_small (m : ℕ) :
    ∑ c ∈ ((range (m - 1)).map (addRightEmbedding 1)).powerset,
      (X : ℚ⟦X⟧) ^ (∑ x ∈ c, x) =
      ∏ i ∈ range (m - 1), (1 + (X : ℚ⟦X⟧) ^ (i + 1)) := by
  calc
    _ = ∑ c ∈ ((range (m - 1)).map (addRightEmbedding 1)).powerset,
          ∏ x ∈ c, (X : ℚ⟦X⟧) ^ x := by
      apply sum_congr rfl
      intro c _
      exact (prod_pow_eq_pow_sum c id (X : ℚ⟦X⟧)).symm
    _ = ∏ i ∈ (range (m - 1)).map (addRightEmbedding 1), (1 + (X : ℚ⟦X⟧) ^ i) :=
      (prod_one_add _).symm
    _ = _ := by rw [prod_map]; rfl

private theorem weighted_shapes (n m k d : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∑ t ∈ shapes n m k d, (X : ℚ⟦X⟧) ^ (∑ x ∈ parts m t, x) =
      ∑ l ∈ Icc ((k + 2) / 2) k,
        X ^ (m + l - 1 + d * (m + l) + (k - l) * m + d.choose 2 + (k - l).choose 2) *
          (∏ i ∈ range (m - 1), (1 + (X : ℚ⟦X⟧) ^ (i + 1))) *
          gaussBinom X (n + d) d * gaussBinom X (l - 1) (k - l) := by
  unfold shapes
  rw [← sum_sigma' _ _ (fun (l : ℕ) (ubc : Finset ℕ × Finset ℕ × Finset ℕ) =>
    (X : ℚ⟦X⟧) ^ (∑ x ∈ parts m ⟨l, ubc⟩, x))]
  apply sum_congr rfl
  intro l hl
  rw [sum_product]
  simp only [sum_product]
  calc
    _ = (∑ u ∈ ((range (n + d)).map (addRightEmbedding (m + l))).powersetCard d,
          (X : ℚ⟦X⟧) ^ (∑ x ∈ u, x)) * X ^ (m + l - 1) *
        (∑ b ∈ ((range (l - 1)).map (addRightEmbedding m)).powersetCard (k - l),
          X ^ (∑ x ∈ b, x)) *
        (∑ c ∈ ((range (m - 1)).map (addRightEmbedding 1)).powerset, X ^ (∑ x ∈ c, x)) := by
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
      rw [parts_sum hm hk (⟨l, u, b, c⟩ : Shape) (mem_shapes.mpr ⟨hl, hu, hb, hc⟩)]
      simp only [pow_add]
    _ = _ := by
      rw [weighted_shift, weighted_shift, weighted_subsets, weighted_subsets, weighted_small]
      simp only [pow_add]
      ring

private theorem exponent_eq (m k d l : ℕ) (h : ℤ) (hm : 1 ≤ m)
    (hd : (d : ℤ) = k - h - 1) (hl : l ∈ Icc ((k + 2) / 2) k) :
    ((k : ℤ) + l * (k - h - 1) + (m - 1) * (2 * k - h - l) +
      (((k : ℤ) - h).toNat.choose 2 : ℕ) + ((k - l).choose 2 : ℕ)).toNat =
      m + l - 1 + d * (m + l) + (k - l) * m + d.choose 2 + (k - l).choose 2 := by
  obtain ⟨hlow, hlk⟩ := mem_Icc.mp hl
  have hlpos : 1 ≤ l := by omega
  have hr : ((k : ℤ) - h).toNat = d + 1 := by omega
  have ha : ((m + l - 1 : ℕ) : ℤ) = m + l - 1 := by omega
  have hb : ((k - l : ℕ) : ℤ) = k - l := by omega
  rw [hr, Nat.choose_succ_succ, Nat.choose_one_right]
  have he : (k : ℤ) + l * (k - h - 1) + (m - 1) * (2 * k - h - l) +
      (d + d.choose 2 : ℕ) + ((k - l).choose 2 : ℕ) =
      ((m + l - 1 + d * (m + l) + (k - l) * m + d.choose 2 +
        (k - l).choose 2 : ℕ) : ℤ) := by
    push_cast
    rw [ha, hb]
    have hh : h = k - d - 1 := by omega
    rw [hh]
    ring
  rw [he, Int.toNat_natCast]

end fixedColumnHook_hook_distinct_genFun

@[expose] public section

open PowerSeries MathlibExt fixedColumnHook_hook_distinct_genFun

/-- **Generating function for fixed column hooks of size $k$ in distinct partitions.** Let $n$,
$m \ge 1$ and $k \ge 1$ be natural numbers and let $h < k$ be an integer.
For a partition $\lambda$, write $\lambda_r$ for its $r$-th largest part ($0$ if it has fewer
than $r$ parts), $\lambda'_m$ for the number of its parts that are at least $m$, and
$h_{r,m}(\lambda) = \lambda_r + \lambda'_m - r - m + 1$ for the hook length of the square $(r, m)$.
The partition $\lambda$ has an $h$-fixed hook in column $m$ at row $r$ when $r \ge 1$,
$m \le \lambda_r$ and $h_{r,m}(\lambda) = r + h$.
The number of partitions $\lambda$ of $n$ into distinct parts that have an $h$-fixed hook in
column $m$ at some row $r \le n$ with $h_{r,m}(\lambda) = k$ equals the coefficient of $q^n$ in
$$
\sum_{l=\lceil (k+1)/2 \rceil}^{k}
q^{k + l(k-h-1) + (m-1)(2k-h-l) + \binom{k-h}{2} + \binom{k-l}{2}}
\frac{(-q;q)_{m-1}}{(q;q)_{k-h-1}} \binom{l-1}{k-l}_q,
$$
where $(q;q)_j = \prod_{i=1}^{j} (1 - q^i)$, $(-q;q)_j = \prod_{i=1}^{j} (1 + q^i)$ and
$\binom{a}{b}_q$ is the Gaussian binomial coefficient.

Source: Philip Cuthbertson, *Fixed Hooks in Arbitrary Columns of Partitions*, INTEGERS 25
(2025), Article A28, Theorem 13 (`integers-2025-A28-thm-13`). -/
public theorem fixedColumnHook_hook_distinct_genFun (n m k : ℕ) (h : ℤ) (hm : 1 ≤ m)
    (hk : 1 ≤ k) (hh : h < k) :
    (((Nat.Partition.distincts n).filter (fun p =>
        ((Finset.Icc 1 n).filter (fun s =>
          IsFixedColumnHook p m s h ∧ partitionHookLength p s m = k)).Nonempty)).card : ℚ) =
      coeff n (∑ l ∈ Finset.Icc ((k + 2) / 2) k,
        X ^ ((k : ℤ) + l * (k - h - 1) + (m - 1) * (2 * k - h - l) +
            (((k : ℤ) - h).toNat.choose 2 : ℕ) + ((k - l).choose 2 : ℕ)).toNat *
          (∏ i ∈ Finset.range (m - 1), (1 + (X : ℚ⟦X⟧) ^ (i + 1))) *
          (qPochFin (X : ℚ⟦X⟧) ((k : ℤ) - h - 1).toNat)⁻¹ * gaussBinom X (l - 1) (k - l))
    := by
  let d := ((k : ℤ) - h - 1).toNat
  have hd : (d : ℤ) = k - h - 1 := Int.toNat_of_nonneg (by omega)
  change ((qualifying n m k h).card : ℚ) = _
  rw [count_shapes n m k d h hm hk hd, weighted_shapes n m k d hm hk, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [exponent_eq m k d l h hm hd hl]
  rw [mul_right_comm _ (gaussBinom X (n + d) d),
    mul_right_comm _ ((qPochFin X d)⁻¹)]
  exact coeff_weighted_gauss n d
    (X ^ (m + l - 1 + d * (m + l) + (k - l) * m + d.choose 2 + (k - l).choose 2) *
      (∏ i ∈ Finset.range (m - 1), (1 + (X : ℚ⟦X⟧) ^ (i + 1))) *
      gaussBinom X (l - 1) (k - l))


end

end MetaMathlibExt
