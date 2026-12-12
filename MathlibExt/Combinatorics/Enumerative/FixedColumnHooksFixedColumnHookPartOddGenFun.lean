/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FixedColumnHooks

/-!
# Odd partitions with a fixed hook in a prescribed column

The generating function separates the rows above the hook, the rows below it in the
same column, and the odd parts shorter than the column index.

Source: Philip Cuthbertson, *Fixed Hooks in Arbitrary Columns of Partitions*, INTEGERS 25
(2025), Article A28, Theorem 8 (`integers-2025-A28-thm-8`), corrected per its proof.
-/

namespace MetaMathlibExt

namespace fixedColumnHook_part_odd_genFun

open Finset PowerSeries MathlibExt

private theorem sum_sym (r w : ℕ) (q : ℚ⟦X⟧) :
    ∑ z ∈ (range (w + 1)).sym r, q ^ z.1.sum = gaussBinom q (r + w) w := by
  induction r generalizing w with
  | zero =>
      rw [sym_zero, sum_singleton]
      change q ^ (0 : Multiset ℕ).sum = _
      simp
  | succ r ihr =>
    induction w with
    | zero =>
      rw [show range (0 + 1) = {0} by ext x; simp, sym_singleton, sum_singleton,
        Sym.val_replicate, Multiset.sum_replicate]
      simp
    | succ w ihw =>
      have he : (range (w + 2)).sym (r + 1) = (range (w + 1)).sym (r + 1) ∪
          ((range (w + 2)).sym r).image (Sym.cons (w + 1)) := by
        ext z
        simp only [mem_union, mem_image, mem_sym_iff, mem_range]
        constructor
        · intro hz
          by_cases hm : w + 1 ∈ z
          · obtain ⟨u, rfl⟩ := Sym.exists_cons_of_mem hm
            refine Or.inr ⟨u, ?_, rfl⟩
            intro x hx
            exact hz x (Sym.mem_cons_of_mem hx)
          · left
            intro x hx
            have := hz x hx
            have : x ≠ w + 1 := fun e => hm (e ▸ hx)
            omega
        · rintro (hz | ⟨u, hu, rfl⟩)
          · intro x hx
            have := hz x hx
            omega
          · intro x hx
            rcases Sym.mem_cons.mp hx with rfl | hx
            · omega
            · exact hu x hx
      have hd : Disjoint ((range (w + 1)).sym (r + 1))
          (((range (w + 2)).sym r).image (Sym.cons (w + 1))) := by
        apply disjoint_left.mpr
        intro z hz hz'
        obtain ⟨u, _, rfl⟩ := mem_image.mp hz'
        have := mem_range.mp (mem_sym_iff.mp hz _ (Sym.mem_cons_self _ _))
        omega
      rw [he, sum_union hd, sum_image]
      · simp only [Sym.cons, Multiset.sum_cons, pow_add, ← mul_sum, ihr, ihw]
        simpa only [pow_add, show r + (w + 1) = r + 1 + w by omega,
          show r + 1 + (w + 1) = (r + 1 + w) + 1 by omega] using
          (gaussBinom_succ_succ q (r + 1 + w) w).symm
      · intro a _ b _ h
        exact (Sym.cons_inj_right _ _ _).mp h

private theorem sum_rectangles (r w : ℕ) (q : ℚ⟦X⟧) :
    ∑ l ∈ ((range (w + 1)).sym r).image (fun z => z.1.sort (· ≥ ·)),
      q ^ l.sum = gaussBinom q (r + w) w := by
  rw [sum_image]
  · simpa only [← Multiset.sum_coe, Multiset.sort_eq] using sum_sym r w q
  · intro a _ b _ h
    apply Subtype.ext
    simpa only [Multiset.sort_eq] using congrArg (fun l : List ℕ => (↑l : Multiset ℕ)) h

private theorem coeff_box_stable (r n : ℕ) (f : ℚ⟦X⟧) :
    coeff n (f * gaussBinom (X ^ 2) (r + n) n) =
      coeff n (f * (qPochFin (X ^ 2) r)⁻¹) := by
  let I : Ideal ℚ⟦X⟧ := Ideal.span {(X : ℚ⟦X⟧) ^ (n + 1)}
  let F := Ideal.Quotient.mk I
  have hx : F X ^ (n + 1) = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have htail : F (qPochFin (X ^ 2) (r + n)) = F (qPochFin (X ^ 2) n) := by
    induction r with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_add, qPochFin_succ, map_mul, ih, map_sub, map_one, ← pow_mul,
        map_pow, pow_eq_zero_of_le (show n + 1 ≤ 2 * (i + n + 1) by omega) hx,
        sub_zero, mul_one]
  have hg := gaussBinom_mul_qPochFin_mul_qPochFin ((X : ℚ⟦X⟧) ^ 2) (r + n) n (by omega)
  simp only [Nat.add_sub_cancel] at hg
  have hu (j : ℕ) := PowerSeries.mul_inv_cancel (qPochFin ((X : ℚ⟦X⟧) ^ 2) j)
    (by simp [qPochFin, map_prod])
  have he : F (gaussBinom (X ^ 2) (r + n) n) = F ((qPochFin (X ^ 2) r)⁻¹) := by
    have e := congrArg F hg
    rw [map_mul, map_mul, htail] at e
    have hn := map_mul_eq_one F (hu n)
    have hr := map_mul_eq_one F (hu r)
    apply left_inv_eq_right_inv _ hr
    apply (IsUnit.of_mul_eq_one _ hn).mul_right_cancel
    rwa [one_mul, mul_right_comm]
  have e : F (f * gaussBinom (X ^ 2) (r + n) n) = F (f * (qPochFin (X ^ 2) r)⁻¹) := by
    rw [map_mul, map_mul, he]
  have hd := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp e)
  simpa only [map_sub, sub_eq_zero] using X_pow_dvd_iff.mp hd n (by omega)

private def smalls (n : ℕ) : ℕ → Finset (Multiset ℕ)
  | 0 => {0}
  | j + 1 => ((range (n + 1)) ×ˢ smalls n j).image
      (fun cp => Multiset.replicate cp.1 (2 * j + 1) + cp.2)

private theorem smalls_bound {n j : ℕ} {c : Multiset ℕ} (hc : c ∈ smalls n j) :
    ∀ x ∈ c, Odd x ∧ x < 2 * j := by
  induction j generalizing c with
  | zero => simp [smalls] at hc; simp [hc]
  | succ j ih =>
    obtain ⟨⟨r, b⟩, h, rfl⟩ := mem_image.mp hc
    have hb := ih (mem_product.mp h).2
    intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · have e := Multiset.eq_of_mem_replicate hx
      subst x
      exact ⟨⟨j, by omega⟩, by omega⟩
    · obtain ⟨ho, hl⟩ := hb x hx
      exact ⟨ho, by omega⟩

private theorem smalls_inj {n j r r' : ℕ} {b b' : Multiset ℕ}
    (hb : b ∈ smalls n j) (hb' : b' ∈ smalls n j)
    (he : Multiset.replicate r (2 * j + 1) + b =
      Multiset.replicate r' (2 * j + 1) + b') : r = r' ∧ b = b' := by
  have hz : b.count (2 * j + 1) = 0 := Multiset.count_eq_zero.mpr
    (fun hx => by have := (smalls_bound hb _ hx).2; omega)
  have hz' : b'.count (2 * j + 1) = 0 := Multiset.count_eq_zero.mpr
    (fun hx => by have := (smalls_bound hb' _ hx).2; omega)
  have e := congrArg (Multiset.count (2 * j + 1)) he
  simp only [Multiset.count_add, Multiset.count_replicate_self, hz, hz', add_zero] at e
  refine ⟨e, ?_⟩
  subst r'
  exact add_left_cancel he

private theorem sum_smalls (n j : ℕ) :
    ∑ c ∈ smalls n j, (X : ℚ⟦X⟧) ^ c.sum =
      ∏ i ∈ range j, ∑ r ∈ range (n + 1), X ^ ((2 * i + 1) * r) := by
  induction j with
  | zero => simp [smalls]
  | succ j ih =>
    rw [smalls, sum_image]
    · simp only [sum_product, Multiset.sum_add, Multiset.sum_replicate, pow_add]
      simp_rw [← mul_sum, ih]
      rw [← sum_mul, prod_range_succ, mul_comm]
      simp [Nat.mul_comm]
    · rintro ⟨r, b⟩ h ⟨r', b'⟩ h' e
      obtain ⟨er, eb⟩ := smalls_inj (mem_product.mp h).2 (mem_product.mp h').2 e
      exact Prod.ext er eb

private noncomputable def oddPoch (j : ℕ) : ℚ⟦X⟧ := ∏ i ∈ range j, (1 - X ^ (2 * i + 1))

private theorem coeff_smalls_stable (n j : ℕ) (f : ℚ⟦X⟧) :
    coeff n (f * ∑ c ∈ smalls n j, X ^ c.sum) = coeff n (f * (oddPoch j)⁻¹) := by
  let I : Ideal ℚ⟦X⟧ := Ideal.span {(X : ℚ⟦X⟧) ^ (n + 1)}
  let F := Ideal.Quotient.mk I
  have hx : F X ^ (n + 1) = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have factor (i : ℕ) :
      F (∑ r ∈ range (n + 1), (X : ℚ⟦X⟧) ^ ((2 * i + 1) * r)) *
        F (1 - X ^ (2 * i + 1)) = 1 := by
    rw [map_sum, map_sub, map_one]
    simp_rw [map_pow, pow_mul]
    rw [geom_sum_mul_neg, ← pow_mul,
      pow_eq_zero_of_le (show n + 1 ≤ (2 * i + 1) * (n + 1) by nlinarith) hx]
    simp
  have he : F (∑ c ∈ smalls n j, (X : ℚ⟦X⟧) ^ c.sum) = F ((oddPoch j)⁻¹) := by
    have hleft : F (∑ c ∈ smalls n j, (X : ℚ⟦X⟧) ^ c.sum) * F (oddPoch j) = 1 := by
      rw [sum_smalls, oddPoch, map_prod, map_prod, ← prod_mul_distrib]
      simp_rw [factor]
      simp
    have hright := map_mul_eq_one F (PowerSeries.mul_inv_cancel (oddPoch j)
      (by simp [oddPoch, map_prod]))
    exact left_inv_eq_right_inv hleft hright
  have e : F (f * ∑ c ∈ smalls n j, X ^ c.sum) = F (f * (oddPoch j)⁻¹) := by
    rw [map_mul, map_mul, he]
  have hd := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp e)
  simpa only [map_sub, sub_eq_zero] using X_pow_dvd_iff.mp hd n (by omega)

private theorem mem_smalls (n j : ℕ) (c : Multiset ℕ)
    (hc : ∀ x ∈ c, Odd x ∧ x < 2 * j) (hn : ∀ x, c.count x ≤ n) : c ∈ smalls n j := by
  induction j generalizing c with
  | zero =>
    have e : c = 0 := Multiset.eq_zero_iff_forall_notMem.mpr
      (fun x hx => by have := (hc x hx).2; omega)
    simp [smalls, e]
  | succ j ih =>
    let b := c.filter (· < 2 * j)
    have hb : b ∈ smalls n j := ih b
      (fun x hx => ⟨(hc x (Multiset.mem_of_mem_filter hx)).1, (by
        have hx' : x ∈ c.filter (fun y => y < 2 * j) := hx
        exact (Multiset.mem_filter.mp hx').2)⟩)
      (fun x => (Multiset.count_le_of_le x (Multiset.filter_le _ _)).trans (hn x))
    have he : c = Multiset.replicate (c.count (2 * j + 1)) (2 * j + 1) + b := by
      rw [← Multiset.filter_eq']
      have hfilter : c.filter (fun x => x = 2 * j + 1) = c.filter (fun x => ¬ x < 2 * j) := by
        apply Multiset.filter_congr
        intro x hx
        obtain ⟨⟨r, hr⟩, hlt⟩ := hc x hx
        omega
      rw [hfilter, add_comm]
      exact (Multiset.filter_add_not (· < 2 * j) c).symm
    rw [smalls]
    exact mem_image.mpr ⟨(c.count (2 * j + 1), b),
      mem_product.mpr ⟨mem_range.mpr (by have := hn (2 * j + 1); omega), hb⟩, he.symm⟩

private theorem gauss_symm (r w : ℕ) :
    gaussBinom ((X : ℚ⟦X⟧) ^ 2) (r + w) w = gaussBinom (X ^ 2) (r + w) r := by
  have h1 := gaussBinom_mul_qPochFin_mul_qPochFin ((X : ℚ⟦X⟧) ^ 2) (r + w) w (by omega)
  have h2 := gaussBinom_mul_qPochFin_mul_qPochFin ((X : ℚ⟦X⟧) ^ 2) (r + w) r (by omega)
  simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left] at h1 h2
  have hu : IsUnit (qPochFin ((X : ℚ⟦X⟧) ^ 2) w * qPochFin (X ^ 2) r) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    simp [qPochFin, map_prod]
  apply hu.mul_right_cancel
  simpa only [← mul_assoc, mul_right_comm] using h1.trans h2.symm

private def largeRows (a k : ℕ) (uv : List ℕ × List ℕ) : List ℕ :=
  uv.1.map (fun x => k + 2 * x) ++ k :: uv.2.map (fun x => a + 2 * x)

private theorem largeRows_sorted {a k d D t n : ℕ} (hk : k = a + 2 * D) {u v : List ℕ}
    (hu : u ∈ ((range (n + 1)).sym (d + t)).image (fun z => z.1.sort (· ≥ ·)))
    (hv : v ∈ ((range (D + 1)).sym t).image (fun z => z.1.sort (· ≥ ·))) :
    (largeRows a k (u, v)).Pairwise (· ≥ ·) := by
  obtain ⟨U, hU, hUe⟩ := mem_image.mp hu
  obtain ⟨V, hV, hVe⟩ := mem_image.mp hv
  have hsu : u.Pairwise (· ≥ ·) := hUe ▸ Multiset.pairwise_sort U.1 _
  have hsv : v.Pairwise (· ≥ ·) := hVe ▸ Multiset.pairwise_sort V.1 _
  have hkv (x : ℕ) (hx : x ∈ v) : x ≤ D := by
    rw [← hVe, Multiset.mem_sort] at hx
    exact Nat.le_of_lt_succ (mem_range.mp (mem_sym_iff.mp hV x hx))
  have hlow : ∀ x ∈ v.map (fun x => a + 2 * x), x ≤ k := by
    rintro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have := hkv i hi
    omega
  refine List.pairwise_append.mpr ⟨hsu.map _ (fun _ _ h => by omega),
    List.pairwise_cons.mpr ⟨hlow, hsv.map _ (fun _ _ h => by omega)⟩, ?_⟩
  intro x hx y hy
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  rcases List.mem_cons.mp hy with rfl | hy
  · omega
  · exact (hlow y hy).trans (by omega)

private theorem largeRows_sum (a k : ℕ) (u v : List ℕ) :
    (largeRows a k (u, v)).sum = (u.length + 1) * k + v.length * a + 2 * (u.sum + v.sum) := by
  simp only [largeRows, List.sum_append, List.sum_cons, List.sum_map_add, List.sum_replicate,
    List.map_const', nsmul_eq_mul]
  have sum2 (l : List ℕ) : (l.map (2 * ·)).sum = 2 * l.sum := by
    simpa using List.sum_map_mul_left l id 2
  rw [sum2, sum2]
  simp only [Nat.cast_id]
  ring

private abbrev Shape := Σ _ : ℕ, (List ℕ × List ℕ) × Multiset ℕ

private def shapes (n d D j : ℕ) : Finset Shape :=
  (range (n + 1)).sigma (fun t =>
    (((range (n + 1)).sym (d + t)).image (fun z => z.1.sort (· ≥ ·)) ×ˢ
      ((range (D + 1)).sym t).image (fun z => z.1.sort (· ≥ ·))) ×ˢ smalls n j)

private def shapeParts (a k : ℕ) (z : Shape) : Multiset ℕ :=
  ↑(largeRows a k z.2.1) + z.2.2

private theorem mem_shapes {n d D j t : ℕ} {u v : List ℕ} {c : Multiset ℕ} :
    (⟨t, (u, v), c⟩ : Shape) ∈ shapes n d D j ↔
      t ≤ n ∧ u ∈ ((range (n + 1)).sym (d + t)).image (fun z => z.1.sort (· ≥ ·)) ∧
        v ∈ ((range (D + 1)).sym t).image (fun z => z.1.sort (· ≥ ·)) ∧
        c ∈ smalls n j := by
  simp [shapes, and_assoc]

private def qualifying (n m k : ℕ) (h : ℤ) : Finset n.Partition :=
  (Nat.Partition.odds n).filter (fun p => ((Icc 1 n).filter (fun s =>
    IsFixedColumnHook p m s h ∧ partitionRowLen p s = k)).Nonempty)

private theorem shapeParts_pos {a k n d D j : ℕ} (ha : 1 ≤ a) (hk : a ≤ k)
    (z : Shape) (hz : z ∈ shapes n d D j) :
    ∀ x ∈ shapeParts a k z, 1 ≤ x := by
  intro x hx
  rcases Multiset.mem_add.mp hx with hx | hx
  · simp only [largeRows, Multiset.mem_coe, List.mem_append, List.mem_cons, List.mem_map] at hx
    rcases hx with ⟨i, _, rfl⟩ | rfl | ⟨i, _, rfl⟩ <;> omega
  · obtain ⟨_, _, _, hc⟩ := mem_shapes.mp hz
    obtain ⟨⟨i, hi⟩, _⟩ := smalls_bound hc x hx
    omega

private theorem row_at {n a : ℕ} (p : n.Partition) (u v : List ℕ) (c : Multiset ℕ)
    (hp : p.parts = ↑(u ++ a :: v) + c) (hu : ∀ x ∈ u, a ≤ x)
    (hv : ∀ x ∈ v, x ≤ a) (hc : ∀ x ∈ c, x ≤ a) :
    partitionRowLen p (u.length + 1) = a := by
  have han : a ≤ n := Nat.Partition.le_of_mem_parts (p := p) (by simp [hp])
  have cols : ((Icc 1 n).filter (fun j => u.length + 1 ≤ partitionColLen p j)) = Icc 1 a := by
    ext j
    simp only [mem_filter, mem_Icc]
    unfold partitionColLen
    rw [hp, Multiset.filter_add, Multiset.filter_coe, Multiset.card_add, Multiset.coe_card,
      List.filter_append, List.length_append]
    by_cases hj : j ≤ a
    · have e : u.filter (fun b => decide (j ≤ b)) = u :=
        List.filter_eq_self.mpr fun b hb => decide_eq_true (hj.trans (hu b hb))
      simp [e, hj, hj.trans han]
      omega
    · have e : v.filter (fun b => decide (j ≤ b)) = [] :=
        List.filter_eq_nil_iff.mpr fun b hb h => hj ((of_decide_eq_true h).trans (hv b hb))
      have ec : c.filter (j ≤ ·) = 0 := Multiset.filter_eq_nil.mpr
        (fun x hx h => hj (h.trans (hc x hx)))
      simp [hj, e, ec, List.length_filter_le]
  rw [partitionRowLen, cols, Nat.card_Icc]
  omega

private theorem largeRows_ge {a k : ℕ} (hak : a ≤ k) (u v : List ℕ) :
    ∀ x ∈ largeRows a k (u, v), a ≤ x := by
  simp only [largeRows, List.mem_append, List.mem_cons, List.mem_map]
  rintro x (⟨i, _, rfl⟩ | rfl | ⟨i, _, rfl⟩) <;> omega

private theorem shapeParts_filter {a k n d D j m : ℕ} (hm : 2 * j ≤ m)
    (hma : m ≤ a) (hak : a ≤ k) (z : Shape) (hz : z ∈ shapes n d D j) :
    (shapeParts a k z).filter (m ≤ ·) = ↑(largeRows a k z.2.1) := by
  obtain ⟨_, _, _, hc⟩ := mem_shapes.mp hz
  have hl : (↑(largeRows a k z.2.1) : Multiset ℕ).filter (m ≤ ·) = ↑(largeRows a k z.2.1) :=
    Multiset.filter_eq_self.mpr fun x hx => hma.trans (largeRows_ge hak _ _ x hx)
  have hs : z.2.2.filter (m ≤ ·) = 0 := Multiset.filter_eq_nil.mpr
    (fun x hx h => by have := (smalls_bound hc x hx).2; omega)
  simp only [shapeParts, Multiset.filter_add, hl, hs, add_zero]

private theorem qualifies_of_shape {n m k a d D j t : ℕ} {h : ℤ}
    (hm : 1 ≤ m) (hmj : 2 * j ≤ m) (hma : m ≤ a) (ha : a = 2 * j + 1)
    (hk : k = a + 2 * D) (hd : (d : ℤ) = k - h - m)
    {u v : List ℕ} {c : Multiset ℕ}
    (hz : (⟨t, (u, v), c⟩ : Shape) ∈ shapes n d D j)
    (p : n.Partition) (hp : p.parts = shapeParts a k ⟨t, (u, v), c⟩) :
    p ∈ qualifying n m k h := by
  obtain ⟨_, hu, hv, hc⟩ := mem_shapes.mp hz
  obtain ⟨Su, hSu, Sue⟩ := mem_image.mp hu
  have hul : u.length = d + t := by
    rw [← Sue, Multiset.length_sort]
    exact Su.2
  obtain ⟨Sv, hSv, Sve⟩ := mem_image.mp hv
  have hvl : v.length = t := by
    rw [← Sve, Multiset.length_sort]
    exact Sv.2
  have hrow := row_at p (u.map (fun x => k + 2 * x)) (v.map (fun x => a + 2 * x)) c hp
    (by simp) (by
      rintro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      rw [← Sve, Multiset.mem_sort] at hi
      have := mem_range.mp (mem_sym_iff.mp hSv i hi)
      omega) (fun x hx => (smalls_bound hc x hx).2.le.trans (by omega))
  rw [List.length_map, hul] at hrow
  have hcol : partitionColLen p m = d + t + 1 + t := by
    rw [partitionColLen, hp, shapeParts_filter hmj hma (by omega) _ hz]
    simp [largeRows, hul, hvl]
    omega
  have hcard : p.parts.card ≤ n := by
    simpa [p.parts_sum] using
      (Multiset.card_nsmul_le_sum (s := p.parts) (a := 1) (fun _ hx => p.parts_pos hx))
  have hcolle : partitionColLen p m ≤ p.parts.card := Multiset.card_le_card (Multiset.filter_le _ _)
  have hodd : p ∈ Nat.Partition.odds n := by
    simp only [Nat.Partition.odds, Nat.Partition.restricted, mem_filter, mem_univ, true_and]
    simp only [Nat.not_even_iff_odd]
    intro x hx
    rw [hp] at hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · simp only [largeRows, Multiset.mem_coe, List.mem_append, List.mem_cons, List.mem_map] at hx
      rcases hx with ⟨i, _, rfl⟩ | rfl | ⟨i, _, rfl⟩
      · exact ⟨j + D + i, by omega⟩
      · exact ⟨j + D, by omega⟩
      · exact ⟨j + i, by omega⟩
    · exact (smalls_bound hc x hx).1
  refine mem_filter.mpr ⟨hodd, ⟨d + t + 1, mem_filter.mpr
    ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ⟨by omega, hm, hrow.ge.trans' (by omega), ?_⟩, hrow⟩⟩⟩
  rw [partitionHookLength, hrow, hcol]
  omega

private theorem shapes_inj {n m k a d D j : ℕ} (hmj : 2 * j ≤ m) (hma : m ≤ a)
    (hk : k = a + 2 * D) {z z' : Shape}
    (hz : z ∈ shapes n d D j) (hz' : z' ∈ shapes n d D j)
    (he : shapeParts a k z = shapeParts a k z') : z = z' := by
  obtain ⟨t, ⟨u, v⟩, c⟩ := z
  obtain ⟨t', ⟨u', v'⟩, c'⟩ := z'
  obtain ⟨_, hu, hv, _⟩ := mem_shapes.mp hz
  obtain ⟨_, hu', hv', _⟩ := mem_shapes.mp hz'
  obtain ⟨Su, hSu, Sue⟩ := mem_image.mp hu
  have hul : u.length = d + t := by
    rw [← Sue, Multiset.length_sort]
    exact Su.2
  obtain ⟨Sv, hSv, Sve⟩ := mem_image.mp hv
  have hvl : v.length = t := by
    rw [← Sve, Multiset.length_sort]
    exact Sv.2
  obtain ⟨Sup, hSup, Supe⟩ := mem_image.mp hu'
  have hu'l : u'.length = d + t' := by
    rw [← Supe, Multiset.length_sort]
    exact Sup.2
  obtain ⟨Svp, hSvp, Svpe⟩ := mem_image.mp hv'
  have hv'l : v'.length = t' := by
    rw [← Svpe, Multiset.length_sort]
    exact Svp.2
  have el := congrArg (Multiset.filter (m ≤ ·)) he
  rw [shapeParts_filter hmj hma (by omega) _ hz,
    shapeParts_filter hmj hma (by omega) _ hz'] at el
  have hl := List.Perm.eq_of_pairwise' (largeRows_sorted hk hu hv) (largeRows_sorted hk hu' hv')
    (Multiset.coe_eq_coe.mp el)
  have hlen := congrArg List.length hl
  simp only [largeRows, List.length_append, List.length_cons, List.length_map,
    hul, hvl,
    hu'l, hv'l] at hlen
  have et : t = t' := by omega
  cases et
  have hlu : (u.map (fun x => k + 2 * x)).length = (u'.map (fun x => k + 2 * x)).length := by
    simp [hul, hu'l]
  obtain ⟨eu, ev⟩ := List.append_inj hl hlu
  have inj (b : ℕ) : Function.Injective (List.map (fun x => b + 2 * x) : List ℕ → List ℕ) :=
    List.map_injective_iff.mpr fun _ _ e => by omega
  have ec : c = c' := by
    change (↑(largeRows a k (u, v)) : Multiset ℕ) + c = ↑(largeRows a k (u', v')) + c' at he
    rw [el] at he
    exact add_left_cancel he
  rw [show u = u' from inj k eu, show v = v' from inj a (List.cons.inj ev).2, ec]

private theorem weighted_shapes (n a k d D j : ℕ) :
    ∑ z ∈ shapes n d D j, (X : ℚ⟦X⟧) ^ (shapeParts a k z).sum =
      ∑ t ∈ range (n + 1), X ^ ((d + t + 1) * k + t * a) *
        gaussBinom (X ^ 2) (d + t + n) n * gaussBinom (X ^ 2) (t + D) t *
        (∑ c ∈ smalls n j, X ^ c.sum) := by
  unfold shapes
  rw [← sum_sigma' _ _ (fun (t : ℕ) z => (X : ℚ⟦X⟧) ^ (shapeParts a k ⟨t, z⟩).sum)]
  apply sum_congr rfl
  intro t _
  simp only [sum_product, shapeParts, Multiset.sum_add, Multiset.sum_coe]
  simp_rw [pow_add, ← mul_sum]
  simp_rw [← sum_mul]
  congr 1
  rw [← sum_rectangles (d + t) n (X ^ 2), ← gauss_symm t D,
    ← sum_rectangles t D (X ^ 2)]
  simp only [mul_sum, sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro v hv
  obtain ⟨Su, hSu, Sue⟩ := mem_image.mp hu
  have hul : u.length = d + t := by
    rw [← Sue, Multiset.length_sort]
    exact Su.2
  obtain ⟨Sv, hSv, Sve⟩ := mem_image.mp hv
  have hvl : v.length = t := by
    rw [← Sve, Multiset.length_sort]
    exact Sv.2
  rw [largeRows_sum, hul, hvl]
  simp only [pow_add, pow_mul, mul_assoc]

private theorem row_in_column {n m k r : ℕ} (p : n.Partition)
    (hm : 1 ≤ m) (hmk : m ≤ k) (hk : partitionRowLen p r = k) :
    r ≤ partitionColLen p m := by
  by_contra! hlt
  have hs : ((Icc 1 n).filter (fun j => r ≤ partitionColLen p j)) ⊆ Icc 1 (m - 1) := by
    intro j hj
    obtain ⟨hj, hcol⟩ := mem_filter.mp hj
    refine mem_Icc.mpr ⟨(mem_Icc.mp hj).1, ?_⟩
    by_contra! hmj
    have hmono : partitionColLen p j ≤ partitionColLen p m :=
      Multiset.card_le_card (Multiset.monotone_filter_right _
        (fun _ h => (by omega : m ≤ j).trans h))
    omega
  have hc := card_le_card hs
  rw [Nat.card_Icc] at hc
  change partitionRowLen p r ≤ _ at hc
  omega

private theorem exists_shape {n m k a d D j : ℕ} {h : ℤ}
    (hm : 1 ≤ m) (hmj : 2 * j ≤ m) (hma : m ≤ a) (ha : a = 2 * j + 1)
    (hk : k = a + 2 * D) (hd : (d : ℤ) = k - h - m)
    (p : n.Partition) (hp : p ∈ qualifying n m k h) :
    ∃ z ∈ shapes n d D j, p.parts = shapeParts a k z := by
  obtain ⟨hodd, r, hr⟩ := mem_filter.mp hp
  obtain ⟨hrn, hhook, hrk⟩ := mem_filter.mp hr
  obtain ⟨hr, _, _, he⟩ := hhook
  rw [partitionHookLength, hrk] at he
  have hpo : ∀ x ∈ p.parts, Odd x := by
    simpa only [Nat.Partition.odds, Nat.Partition.restricted, mem_filter, mem_univ, true_and,
      Nat.not_even_iff_odd] using hodd
  let L := p.parts.filter (m ≤ ·)
  let c := p.parts.filter (· < m)
  have hsplit : L + c = p.parts := by
    simpa only [not_le] using Multiset.filter_add_not (m ≤ ·) p.parts
  let l := L.sort (· ≥ ·)
  have hl : (↑l : Multiset ℕ) = L := Multiset.sort_eq ..
  have hlen : r ≤ l.length := by
    have hcol := row_in_column p hm (by omega) hrk
    change r ≤ L.card at hcol
    simpa only [← hl, Multiset.coe_card] using hcol
  let i := r - 1
  have hi : i < l.length := by dsimp [i]; omega
  let u := l.take i
  let v := l.drop (i + 1)
  let b := l[i]
  have hl' : u ++ b :: v = l := by
    simpa only [u, b, v, List.getElem_cons_drop hi] using List.take_append_drop i l
  have hparts : p.parts = ↑(u ++ b :: v) + c := by rw [hl', hl, hsplit]
  have hs : (u ++ b :: v).Pairwise (· ≥ ·) := hl' ▸ Multiset.pairwise_sort L (· ≥ ·)
  obtain ⟨hus, hvs, huv⟩ := List.pairwise_append.mp hs
  obtain ⟨hvb, hvs⟩ := List.pairwise_cons.mp hvs
  have hub (x) (hx : x ∈ u) : b ≤ x := huv x hx b List.mem_cons_self
  have hbl : b ∈ L := by rw [← hl, ← hl']; simp
  have hbm : m ≤ b := Multiset.of_mem_filter hbl
  have hui : u.length = i := List.length_take.trans (Nat.min_eq_left hi.le)
  have hur : u.length + 1 = r := by dsimp [i] at hui; omega
  have hcb (x) (hx : x ∈ c) : x ≤ b := by
    have hx' : x ∈ p.parts.filter (fun y => y < m) := hx
    have hxm : x < m := (Multiset.mem_filter.mp hx').2
    omega
  have hb := row_at p u v c hparts hub hvb hcb
  rw [hur, hrk] at hb
  have hcl : partitionColLen p m = u.length + (v.length + 1) := by
    change L.card = _
    rw [← hl, ← hl']
    simp
  have hud : u.length = d + v.length := by omega
  have hcard : p.parts.card ≤ n := by
    simpa [p.parts_sum] using
      (Multiset.card_nsmul_le_sum (s := p.parts) (a := 1) (fun _ hx => p.parts_pos hx))
  have hpn : L.card ≤ n := (Multiset.card_le_card (Multiset.filter_le _ _)).trans hcard
  have hvn : v.length ≤ n := by rw [← hl, ← hl'] at hpn; simp only [Multiset.coe_card,
      List.length_append, List.length_cons] at hpn; omega
  have hmem (x) (hx : x ∈ u ∨ x ∈ v) : x ∈ p.parts := by
    rw [hparts]
    simp only [Multiset.mem_add, Multiset.mem_coe, List.mem_append, List.mem_cons]
    rcases hx with hx | hx
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr (Or.inr hx))
  have hlow (x) (hx : x ∈ v) : a ≤ x := by
    have hxL : x ∈ L := by rw [← hl, ← hl']; simp [hx]
    have hxm : m ≤ x := Multiset.of_mem_filter hxL
    obtain ⟨q, hq⟩ := hpo x (hmem x (Or.inr hx))
    omega
  let upper := u.map (fun x => (x - k) / 2)
  let lower := v.map (fun x => (x - a) / 2)
  have hu : upper ∈ ((range (n + 1)).sym (d + v.length)).image (fun z => z.1.sort (· ≥ ·)) := by
    let U : Sym ℕ (d + v.length) := ⟨↑upper, by simpa [upper] using hud⟩
    refine mem_image.mpr ⟨U, mem_sym_iff.mpr ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have hyn : y ≤ n := Nat.Partition.le_of_mem_parts (hmem y (Or.inl hy))
      exact mem_range.mpr (by omega)
    · exact List.Perm.eq_of_pairwise' (Multiset.pairwise_sort U.1 _)
        (hus.map _ (fun _ _ e => by omega))
        (Multiset.coe_eq_coe.mp (Multiset.sort_eq U.1 _))
  have hv : lower ∈ ((range (D + 1)).sym v.length).image (fun z => z.1.sort (· ≥ ·)) := by
    let V : Sym ℕ v.length := ⟨↑lower, by simp [lower]⟩
    refine mem_image.mpr ⟨V, mem_sym_iff.mpr ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have := (hvb y hy).trans hb.ge
      exact mem_range.mpr (by omega)
    · exact List.Perm.eq_of_pairwise' (Multiset.pairwise_sort V.1 _)
        (hvs.map _ (fun _ _ e => by omega))
        (Multiset.coe_eq_coe.mp (Multiset.sort_eq V.1 _))
  have hc : c ∈ smalls n j := by
    apply mem_smalls
    · intro x hx
      have hxp : x ∈ p.parts := Multiset.mem_of_mem_filter hx
      obtain ⟨q, hq⟩ := hpo x hxp
      have hx' : x ∈ p.parts.filter (fun y => y < m) := hx
      have hxm : x < m := (Multiset.mem_filter.mp hx').2
      exact ⟨⟨q, hq⟩, by omega⟩
    · intro x
      exact (Multiset.count_le_card x c).trans
        ((Multiset.card_le_card (Multiset.filter_le _ _)).trans hcard)
  have unshift (w : List ℕ) (b : ℕ) (hbodd : Odd b)
      (hw : ∀ x ∈ w, b ≤ x ∧ Odd x) :
      (w.map (fun x => (x - b) / 2)).map (fun x => b + 2 * x) = w := by
    simpa only [List.map_map] using (List.map_congr_left
      (f := (fun x => b + 2 * x) ∘ (fun x => (x - b) / 2)) (g := id)
      (fun x hx => by
        obtain ⟨hle, ⟨q, hq⟩⟩ := hw x hx
        obtain ⟨r, hr⟩ := hbodd
        dsimp only [Function.comp_apply, id_eq]
        omega)).trans
      (List.map_id _)
  refine ⟨⟨v.length, (upper, lower), c⟩, mem_shapes.mpr ⟨hvn, hu, hv, hc⟩, ?_⟩
  change p.parts = ↑(upper.map (fun x => k + 2 * x) ++ k :: lower.map (fun x => a + 2 * x)) + c
  rw [show upper.map (fun x => k + 2 * x) = u from unshift u k ⟨j + D, by omega⟩
    (fun x hx => ⟨hb.le.trans (hub x hx), hpo x (hmem x (Or.inl hx))⟩),
    show lower.map (fun x => a + 2 * x) = v from unshift v a ⟨j, by omega⟩
    (fun x hx => ⟨hlow x hx, hpo x (hmem x (Or.inr hx))⟩), hb]
  exact hparts

private theorem count_shapes (n m k a d D j : ℕ) (h : ℤ)
    (hm : 1 ≤ m) (hmj : 2 * j ≤ m) (hma : m ≤ a) (ha : a = 2 * j + 1)
    (hk : k = a + 2 * D) (hd : (d : ℤ) = k - h - m) :
    ((qualifying n m k h).card : ℚ) =
      coeff n (∑ z ∈ shapes n d D j, (X : ℚ⟦X⟧) ^ (shapeParts a k z).sum) := by
  let S := (shapes n d D j).filter (fun z => n = (shapeParts a k z).sum)
  let assemble (z : Shape) (hz : z ∈ S) : n.Partition :=
    ⟨shapeParts a k z, fun hx => shapeParts_pos (by omega) (by omega) z (mem_filter.mp hz).1 _ hx,
      (mem_filter.mp hz).2.symm⟩
  have e : S.card = (qualifying n m k h).card := by
    apply card_bij assemble
    · rintro ⟨t, ⟨u, v⟩, c⟩ hz
      exact qualifies_of_shape hm hmj hma ha hk hd (mem_filter.mp hz).1 _ rfl
    · intro z hz z' hz' e
      exact shapes_inj hmj hma hk (mem_filter.mp hz).1 (mem_filter.mp hz').1
        (congrArg Nat.Partition.parts e)
    · intro p hp
      obtain ⟨z, hz, he⟩ := exists_shape hm hmj hma ha hk hd p hp
      have hn := p.parts_sum
      rw [he] at hn
      exact ⟨z, mem_filter.mpr ⟨hz, hn.symm⟩, Nat.Partition.ext he.symm⟩
  rw [← e, map_sum]
  simpa only [coeff_X_pow] using (sum_boole (R := ℚ)
    (fun z : Shape => n = (shapeParts a k z).sum) (shapes n d D j)).symm

private theorem count_series (n m k a d D j : ℕ) (h : ℤ)
    (hm : 1 ≤ m) (hmj : 2 * j ≤ m) (hma : m ≤ a) (ha : a = 2 * j + 1)
    (hk : k = a + 2 * D) (hd : (d : ℤ) = k - h - m) :
    ((qualifying n m k h).card : ℚ) =
      coeff n (∑ t ∈ range (n + 1), X ^ ((d + t + 1) * k + t * a) *
        (qPochFin (X ^ 2) (d + t) * oddPoch j)⁻¹ * gaussBinom (X ^ 2) (t + D) t) := by
  rw [count_shapes n m k a d D j h hm hmj hma ha hk hd, weighted_shapes, map_sum, map_sum]
  apply sum_congr rfl
  intro t _
  rw [coeff_smalls_stable]
  rw [mul_right_comm _ (gaussBinom (X ^ 2) (d + t + n) n),
    mul_right_comm _ (gaussBinom (X ^ 2) (d + t + n) n), coeff_box_stable]
  congr 1
  rw [PowerSeries.mul_inv_rev]
  ring

end fixedColumnHook_part_odd_genFun

@[expose] public section

open PowerSeries MathlibExt fixedColumnHook_part_odd_genFun

/-- **Odd partitions with a fixed hook in a given column arising from an odd part.** Let $n$, $m$
and $k$ be natural numbers with $1 \le m \le k$ and $k$ odd, and let $h$ be an integer with
$h \le k - m$. Count the partitions $\lambda$ of $n$ into odd parts that have an $h$-fixed hook in
column $m$ at some row $s$ with $\lambda_s = k$. Write $(q^2;q^2)_j = \prod_{i<j} (1 - q^{2i+2})$
and $(q;q^2)_j = \prod_{i<j} (1 - q^{2i+1})$, write $\binom{a}{b}_{q^2}$ for the Gaussian binomial
coefficient in $q^2$, and put $s_t = k - h - m + 1 + t$ for $t \ge 0$. If $m$ is odd, the count is
the coefficient of $q^n$ in
$$\sum_{t=0}^{n} \frac{q^{s_t(k+m)+m(m+h-k-1)}}{(q^2;q^2)_{s_t-1}\,(q;q^2)_{(m-1)/2}}
\binom{t+(k-m)/2}{t}_{q^2},$$
and if $m$ is even, it is the coefficient of $q^n$ in
$$\sum_{t=0}^{n} \frac{q^{s_t(k+m+1)+(m+1)(h-k)+m^2-1}}{(q^2;q^2)_{s_t-1}\,(q;q^2)_{m/2}}
\binom{t+(k-m-1)/2}{t}_{q^2}.$$

Here $s_t \ge 1$ and the exponents are positive. The half used in each branch is a nonnegative
integer: $(k-m)/2$ when $m$ is odd and $(k-m-1)/2$ when $m$ is even, since $k$ is odd. The $t$-th
term has no monomial below $q^t$, so the count is also the coefficient of $q^n$ in the full series
over all $s = s_t \ge k - h - m + 1$; that consequence is not stated here. In the paper's notation
the bottom index of the Gaussian binomial is $j = s + h - k + m - 1 = t$.

Corrected reading: as printed, the Gaussian binomials are $\binom{s+h-k+(k-m)/2}{s+h-k}_{q^2}$ and
the even-$m$ exponent is $s(k+m+1)+m(h-k+m)+h-k+1$, which is larger by $2$. Both are slips in
reindexing $k + m - 1 \mapsto k$ the $m = 1$ formula in the paper's proof (its binomial index
$s + h - k$ becomes $s + h - k + m - 1$, and its displayed even-$m$ exponent simplifies to the
one stated here). As printed the statement is false: for $m = k = 3$, $h = 0$, the partition
$(3)$ of $3$ has the $0$-fixed hook $h_{1,3} = 1$, but the printed series has no $q^3$ term (its
first term is $q^{15}$); for $m = 2$, $k = 3$, $h = 0$ the count for $n = 6$ is $1$ and the
printed series has no $q^6$ term.

Source: Philip Cuthbertson, *Fixed Hooks in Arbitrary Columns of Partitions*, INTEGERS 25
(2025), Article A28, Theorem 8 (`integers-2025-A28-thm-8`), corrected per its proof. -/
public theorem fixedColumnHook_part_odd_genFun (n m k : ℕ) (h : ℤ) (hm : 1 ≤ m)
    (hmk : m ≤ k) (hk : Odd k) (hh : h + m ≤ k) :
    let oddPoch : ℕ → ℚ⟦X⟧ := fun j => ∏ i ∈ Finset.range j, (1 - X ^ (2 * i + 1))
    (((Nat.Partition.odds n).filter (fun p =>
        ((Finset.Icc 1 n).filter (fun s =>
          IsFixedColumnHook p m s h ∧ partitionRowLen p s = k)).Nonempty)).card : ℚ) =
      coeff n (∑ t ∈ Finset.range (n + 1),
        let s : ℤ := k - h - m + 1 + t
        if Odd m then
          X ^ (s * (k + m) + m * (m + h - k - 1)).toNat *
            (qPochFin ((X : ℚ⟦X⟧) ^ 2) (s - 1).toNat * oddPoch ((m - 1) / 2))⁻¹ *
            gaussBinom (X ^ 2) (t + (k - m) / 2) t
        else
          X ^ (s * (k + m + 1) + (m + 1) * (h - k) + m ^ 2 - 1).toNat *
            (qPochFin ((X : ℚ⟦X⟧) ^ 2) (s - 1).toNat * oddPoch (m / 2))⁻¹ *
            gaussBinom (X ^ 2) (t + (k - m - 1) / 2) t)
    := by
  let d := ((k : ℤ) - h - m).toNat
  have hd : (d : ℤ) = k - h - m := Int.toNat_of_nonneg (by omega)
  by_cases ho : Odd m
  · let j := (m - 1) / 2
    let D := (k - m) / 2
    have ha : m = 2 * j + 1 := by obtain ⟨q, hq⟩ := ho; dsimp [j]; omega
    have hk' : k = m + 2 * D := by obtain ⟨q, hq⟩ := hk; dsimp [D]; omega
    have hc := count_series n m k m d D j h hm (by omega) le_rfl ha hk' hd
    dsimp only
    change ((qualifying n m k h).card : ℚ) = _
    rw [hc, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro t _
    simp only [ho, ite_eq_left]
    have hden : (k : ℤ) - h - m + 1 + t - 1 = ((d + t : ℕ) : ℤ) := by omega
    have hexp : ((k : ℤ) - h - m + 1 + t) * (k + m) + m * (m + h - k - 1) =
        (((d + t + 1) * k + t * m : ℕ) : ℤ) := by
      push_cast
      rw [hd]
      ring
    rw [hexp, hden, Int.toNat_natCast, Int.toNat_natCast]
    rfl
  · let j := m / 2
    let a := m + 1
    let D := (k - m - 1) / 2
    have ha : a = 2 * j + 1 := by
      have hmEven : Even m := (Nat.not_odd_iff_even).mp ho
      obtain ⟨q, hq⟩ := hmEven
      dsimp [a, j]
      omega
    have hk' : k = a + 2 * D := by obtain ⟨q, hq⟩ := hk; dsimp [D, a]; omega
    have hc := count_series n m k a d D j h hm (by omega) (by dsimp [a]; omega) ha hk' hd
    dsimp only
    change ((qualifying n m k h).card : ℚ) = _
    rw [hc, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro t _
    simp only [ho]
    have hden : (k : ℤ) - h - m + 1 + t - 1 = ((d + t : ℕ) : ℤ) := by omega
    have hexp : ((k : ℤ) - h - m + 1 + t) * (k + m + 1) + (m + 1) * (h - k) + m ^ 2 - 1 =
        (((d + t + 1) * k + t * a : ℕ) : ℤ) := by
      dsimp [a]
      rw [hd]
      ring
    rw [hexp, hden, Int.toNat_natCast, Int.toNat_natCast]
    rfl

end

end MetaMathlibExt
