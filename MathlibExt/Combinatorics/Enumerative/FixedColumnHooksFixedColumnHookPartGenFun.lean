/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FixedColumnHooks
public import MathlibExt.Combinatorics.Enumerative.GaussianBinomialSeries

/-!
# Fixed hooks in a prescribed column arising from a part of size `k`

Fix a step `e ≥ 1` and count the partitions into parts congruent to `1` modulo `e` that have an
`h`-fixed hook in column `m` at a row of length `k`. Such a partition splits into the rows above
the hook (parts `k + e * x`), the hook's own row, the rows below it that still reach column `m`
(parts `a + e * x`, where `a` is the least admissible part that is at least `m`), and the parts
shorter than `m` (parts `e * i + 1`).

The rows below the hook contribute an exact Gaussian binomial factor in `q ^ e`. The rows above
the hook are counted by a Gaussian binomial in `q ^ e` that agrees with `1 / (q^e; q^e)_{d+t}`
below degree `n + 1`, and the short parts by a product of truncated geometric sums that agrees
with the product of the `1 / (1 - q ^ (e * i + 1))` there.

The step `e = 1` gives Theorem 7 of the source, proved below, and the step `e = 2` its
Theorem 8, derived in `FixedColumnHooksFixedColumnHookPartOddGenFun`.

Source: Philip Cuthbertson, *Fixed Hooks in Arbitrary Columns of Partitions*, INTEGERS 25
(2025), Article A28, Theorems 7 and 8 (`integers-2025-A28-thm-7`, `integers-2025-A28-thm-8`).
-/

namespace MetaMathlibExt

namespace card_fixedColumnHook_part_progression

open Finset PowerSeries MathlibExt

private theorem step_lt {e i j : ℕ} (hi : i < j) : e * i + e ≤ e * j := by
  have := Nat.mul_le_mul_left e hi
  rwa [Nat.mul_succ] at this

private theorem exists_of_mod {e x : ℕ} (he : 1 ≤ e) (hx : 1 ≤ x) (hmod : x % e = 1 % e) :
    ∃ i, x = e * i + 1 := by
  rcases Nat.lt_or_ge 1 e with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at hmod
    exact ⟨x / e, by have := Nat.div_add_mod x e; omega⟩
  · obtain rfl : e = 1 := by omega
    exact ⟨x - 1, by omega⟩

private theorem mod_of_exists {e x : ℕ} (h : ∃ i, x = e * i + 1) : x % e = 1 % e := by
  obtain ⟨i, rfl⟩ := h
  simp [Nat.add_mod]

/-- The multisets with parts `e * i + 1` for `i < j`, each of multiplicity at most `n`. -/
private def smalls (n e : ℕ) : ℕ → Finset (Multiset ℕ)
  | 0 => {0}
  | j + 1 => ((range (n + 1)) ×ˢ smalls n e j).image
      (fun cp => Multiset.replicate cp.1 (e * j + 1) + cp.2)

private theorem smalls_bound {n e j : ℕ} {c : Multiset ℕ} (hc : c ∈ smalls n e j) :
    ∀ x ∈ c, ∃ i < j, x = e * i + 1 := by
  induction j generalizing c with
  | zero => simp [smalls] at hc; simp [hc]
  | succ j ih =>
    obtain ⟨⟨r, b⟩, h, rfl⟩ := mem_image.mp hc
    have hb := ih (mem_product.mp h).2
    intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · exact ⟨j, by omega, Multiset.eq_of_mem_replicate hx⟩
    · obtain ⟨i, hi, rfl⟩ := hb x hx
      exact ⟨i, by omega, rfl⟩

private theorem smalls_lt {n e j m : ℕ} (hjm : e * j + 1 < m + e) {c : Multiset ℕ}
    (hc : c ∈ smalls n e j) : ∀ x ∈ c, 1 ≤ x ∧ x < m := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := smalls_bound hc x hx
  have := step_lt (e := e) hi
  omega

private theorem smalls_inj {n e j r r' : ℕ} (he : 1 ≤ e) {b b' : Multiset ℕ}
    (hb : b ∈ smalls n e j) (hb' : b' ∈ smalls n e j)
    (heq : Multiset.replicate r (e * j + 1) + b = Multiset.replicate r' (e * j + 1) + b') :
    r = r' ∧ b = b' := by
  have hz (c : Multiset ℕ) (hc : c ∈ smalls n e j) : c.count (e * j + 1) = 0 :=
    Multiset.count_eq_zero.mpr (fun hx => by
      obtain ⟨i, hi, hie⟩ := smalls_bound hc _ hx
      have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < e) (by omega : e * j = e * i)
      omega)
  have hcount := congrArg (Multiset.count (e * j + 1)) heq
  simp only [Multiset.count_add, Multiset.count_replicate_self, hz b hb, hz b' hb',
    add_zero] at hcount
  refine ⟨hcount, ?_⟩
  subst r'
  exact add_left_cancel heq

private theorem sum_smalls (n e j : ℕ) (he : 1 ≤ e) :
    ∑ c ∈ smalls n e j, (X : ℚ⟦X⟧) ^ c.sum =
      ∏ i ∈ range j, ∑ r ∈ range (n + 1), X ^ ((e * i + 1) * r) := by
  induction j with
  | zero => simp [smalls]
  | succ j ih =>
    rw [smalls, sum_image]
    · simp only [sum_product, Multiset.sum_add, Multiset.sum_replicate, pow_add]
      simp_rw [← mul_sum, ih]
      rw [← sum_mul, prod_range_succ, mul_comm]
      simp [Nat.mul_comm]
    · rintro ⟨r, b⟩ h ⟨r', b'⟩ h' heq
      obtain ⟨er, eb⟩ := smalls_inj he (mem_product.mp h).2 (mem_product.mp h').2 heq
      exact Prod.ext er eb

/-- Below degree `n + 1`, the multisets of `smalls n e j` are counted by
`1 / ∏ i < j, (1 - q ^ (e * i + 1))`. -/
private theorem coeff_smalls_stable (n e j : ℕ) (he : 1 ≤ e) (f : ℚ⟦X⟧) :
    coeff n (f * ∑ c ∈ smalls n e j, X ^ c.sum) =
      coeff n (f * (∏ i ∈ range j, (1 - X ^ (e * i + 1)))⁻¹) := by
  let I : Ideal ℚ⟦X⟧ := Ideal.span {(X : ℚ⟦X⟧) ^ (n + 1)}
  let F := Ideal.Quotient.mk I
  have hx : F X ^ (n + 1) = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have factor (i : ℕ) :
      F (∑ r ∈ range (n + 1), (X : ℚ⟦X⟧) ^ ((e * i + 1) * r)) *
        F (1 - X ^ (e * i + 1)) = 1 := by
    rw [map_sum, map_sub, map_one]
    simp_rw [map_pow, pow_mul]
    rw [geom_sum_mul_neg, ← pow_mul,
      pow_eq_zero_of_le (Nat.le_mul_of_pos_left (n + 1) (Nat.succ_pos _)) hx]
    simp
  have hsum : F (∑ c ∈ smalls n e j, (X : ℚ⟦X⟧) ^ c.sum) =
      F ((∏ i ∈ range j, (1 - X ^ (e * i + 1)))⁻¹) := by
    have hleft : F (∑ c ∈ smalls n e j, (X : ℚ⟦X⟧) ^ c.sum) *
        F (∏ i ∈ range j, (1 - X ^ (e * i + 1))) = 1 := by
      rw [sum_smalls n e j he, map_prod, map_prod, ← prod_mul_distrib]
      simp_rw [factor]
      simp
    have hright := map_mul_eq_one F (PowerSeries.mul_inv_cancel
      (∏ i ∈ range j, (1 - (X : ℚ⟦X⟧) ^ (e * i + 1))) (by simp [map_prod]))
    exact left_inv_eq_right_inv hleft hright
  have hF : F (f * ∑ c ∈ smalls n e j, X ^ c.sum) =
      F (f * (∏ i ∈ range j, (1 - X ^ (e * i + 1)))⁻¹) := by
    rw [map_mul, map_mul, hsum]
  have hd := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hF)
  simpa only [map_sub, sub_eq_zero] using X_pow_dvd_iff.mp hd n (by omega)

private theorem mem_smalls (n e j : ℕ) (he : 1 ≤ e) (c : Multiset ℕ)
    (hc : ∀ x ∈ c, ∃ i < j, x = e * i + 1) (hn : ∀ x, c.count x ≤ n) : c ∈ smalls n e j := by
  induction j generalizing c with
  | zero =>
    have h0 : c = 0 := Multiset.eq_zero_iff_forall_notMem.mpr
      (fun x hx => by obtain ⟨i, hi, _⟩ := hc x hx; omega)
    simp [smalls, h0]
  | succ j ih =>
    let b := c.filter (· < e * j + 1)
    have hb : b ∈ smalls n e j := ih b
      (fun x hx => by
        have hx' : x ∈ c.filter (fun y => y < e * j + 1) := hx
        obtain ⟨hxc, hlt⟩ := Multiset.mem_filter.mp hx'
        obtain ⟨i, hi, rfl⟩ := hc x hxc
        refine ⟨i, ?_, rfl⟩
        by_contra hij
        have hij' : i = j := by omega
        subst hij'
        omega)
      (fun x => (Multiset.count_le_of_le x (Multiset.filter_le _ _)).trans (hn x))
    have hrep : c = Multiset.replicate (c.count (e * j + 1)) (e * j + 1) + b := by
      rw [← Multiset.filter_eq']
      have hfilter : c.filter (fun x => x = e * j + 1) =
          c.filter (fun x => ¬ x < e * j + 1) := by
        apply Multiset.filter_congr
        intro x hx
        obtain ⟨i, hi, rfl⟩ := hc x hx
        rcases Nat.lt_or_ge i j with hij | hij
        · have := step_lt (e := e) hij
          omega
        · have hij' : i = j := by omega
          subst hij'
          omega
      rw [hfilter, add_comm]
      exact (Multiset.filter_add_not (· < e * j + 1) c).symm
    rw [smalls]
    exact mem_image.mpr ⟨(c.count (e * j + 1), b),
      mem_product.mpr ⟨mem_range.mpr (by have := hn (e * j + 1); omega), hb⟩, hrep.symm⟩

/-- The rows of length at least `m`: those above the hook (`k + e * x`), the hook's row (`k`),
and those below it (`a + e * x`). -/
private def largeRows (e a k : ℕ) (uv : List ℕ × List ℕ) : List ℕ :=
  uv.1.map (fun x => k + e * x) ++ k :: uv.2.map (fun x => a + e * x)

private theorem largeRows_sorted {e a k d D t n : ℕ} (hk : k = a + e * D) {u v : List ℕ}
    (hu : u ∈ ((range (n + 1)).sym (d + t)).image (fun z => z.1.sort (· ≥ ·)))
    (hv : v ∈ ((range (D + 1)).sym t).image (fun z => z.1.sort (· ≥ ·))) :
    (largeRows e a k (u, v)).Pairwise (· ≥ ·) := by
  obtain ⟨U, hU, hUe⟩ := mem_image.mp hu
  obtain ⟨V, hV, hVe⟩ := mem_image.mp hv
  have hsu : u.Pairwise (· ≥ ·) := hUe ▸ Multiset.pairwise_sort U.1 _
  have hsv : v.Pairwise (· ≥ ·) := hVe ▸ Multiset.pairwise_sort V.1 _
  have hkv (x : ℕ) (hx : x ∈ v) : x ≤ D := by
    rw [← hVe, Multiset.mem_sort] at hx
    exact Nat.le_of_lt_succ (mem_range.mp (mem_sym_iff.mp hV x hx))
  have hlow : ∀ x ∈ v.map (fun x => a + e * x), x ≤ k := by
    rintro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have := Nat.mul_le_mul_left e (hkv i hi)
    omega
  refine List.pairwise_append.mpr ⟨hsu.map _ (fun _ _ h => Nat.add_le_add_left
      (Nat.mul_le_mul_left e h) _),
    List.pairwise_cons.mpr ⟨hlow, hsv.map _ (fun _ _ h => Nat.add_le_add_left
      (Nat.mul_le_mul_left e h) _)⟩, ?_⟩
  intro x hx y hy
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  rcases List.mem_cons.mp hy with rfl | hy
  · omega
  · exact (hlow y hy).trans (by omega)

private theorem sum_map_step (b e : ℕ) (l : List ℕ) :
    (l.map (fun x => b + e * x)).sum = l.length * b + e * l.sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons]
    ring

private theorem largeRows_sum (e a k : ℕ) (u v : List ℕ) :
    (largeRows e a k (u, v)).sum =
      (u.length + 1) * k + v.length * a + e * (u.sum + v.sum) := by
  simp only [largeRows, List.sum_append, List.sum_cons, sum_map_step]
  ring

private abbrev Shape := Σ _ : ℕ, (List ℕ × List ℕ) × Multiset ℕ

private def shapes (n e d D j : ℕ) : Finset Shape :=
  (range (n + 1)).sigma (fun t =>
    (((range (n + 1)).sym (d + t)).image (fun z => z.1.sort (· ≥ ·)) ×ˢ
      ((range (D + 1)).sym t).image (fun z => z.1.sort (· ≥ ·))) ×ˢ smalls n e j)

private def shapeParts (e a k : ℕ) (z : Shape) : Multiset ℕ :=
  ↑(largeRows e a k z.2.1) + z.2.2

private theorem mem_shapes {n e d D j t : ℕ} {u v : List ℕ} {c : Multiset ℕ} :
    (⟨t, (u, v), c⟩ : Shape) ∈ shapes n e d D j ↔
      t ≤ n ∧ u ∈ ((range (n + 1)).sym (d + t)).image (fun z => z.1.sort (· ≥ ·)) ∧
        v ∈ ((range (D + 1)).sym t).image (fun z => z.1.sort (· ≥ ·)) ∧
        c ∈ smalls n e j := by
  simp [shapes, and_assoc]

private def qualifying (n e m k : ℕ) (h : ℤ) : Finset n.Partition :=
  (Finset.univ : Finset n.Partition).filter (fun p => (∀ x ∈ p.parts, x % e = 1 % e) ∧
    ((Icc 1 n).filter (fun s => IsFixedColumnHook p m s h ∧ partitionRowLen p s = k)).Nonempty)

private theorem largeRows_ge {e a k : ℕ} (hak : a ≤ k) (u v : List ℕ) :
    ∀ x ∈ largeRows e a k (u, v), a ≤ x := by
  simp only [largeRows, List.mem_append, List.mem_cons, List.mem_map]
  rintro x (⟨i, _, rfl⟩ | rfl | ⟨i, _, rfl⟩) <;> omega

private theorem shapeParts_pos {e a k n d D j : ℕ} (ha : 1 ≤ a) (hak : a ≤ k)
    (z : Shape) (hz : z ∈ shapes n e d D j) :
    ∀ x ∈ shapeParts e a k z, 1 ≤ x := by
  intro x hx
  rcases Multiset.mem_add.mp hx with hx | hx
  · exact ha.trans (largeRows_ge hak _ _ x hx)
  · obtain ⟨_, _, _, hc⟩ := mem_shapes.mp hz
    obtain ⟨i, _, rfl⟩ := smalls_bound hc x hx
    omega

private theorem shapeParts_filter {e a k n d D j m : ℕ} (hjm : e * j + 1 < m + e)
    (hma : m ≤ a) (hak : a ≤ k) (z : Shape) (hz : z ∈ shapes n e d D j) :
    (shapeParts e a k z).filter (m ≤ ·) = ↑(largeRows e a k z.2.1) := by
  obtain ⟨_, _, _, hc⟩ := mem_shapes.mp hz
  have hl : (↑(largeRows e a k z.2.1) : Multiset ℕ).filter (m ≤ ·) =
      ↑(largeRows e a k z.2.1) :=
    Multiset.filter_eq_self.mpr fun x hx => hma.trans (largeRows_ge hak _ _ x hx)
  have hs : z.2.2.filter (m ≤ ·) = 0 := Multiset.filter_eq_nil.mpr
    (fun x hx h => by have := (smalls_lt hjm hc x hx).2; omega)
  simp only [shapeParts, Multiset.filter_add, hl, hs, add_zero]

private theorem qualifies_of_shape {n e m k a d D j t : ℕ} {h : ℤ}
    (hm : 1 ≤ m) (hjm : e * j + 1 < m + e) (hma : m ≤ a) (ha : a = e * j + 1)
    (hk : k = a + e * D) (hd : (d : ℤ) = k - h - m)
    {u v : List ℕ} {c : Multiset ℕ}
    (hz : (⟨t, (u, v), c⟩ : Shape) ∈ shapes n e d D j)
    (p : n.Partition) (hp : p.parts = shapeParts e a k ⟨t, (u, v), c⟩) :
    p ∈ qualifying n e m k h := by
  obtain ⟨_, hu, hv, hc⟩ := mem_shapes.mp hz
  obtain ⟨Su, hSu, Sue⟩ := mem_image.mp hu
  have hul : u.length = d + t := by
    rw [← Sue, Multiset.length_sort]
    exact Su.2
  obtain ⟨Sv, hSv, Sve⟩ := mem_image.mp hv
  have hvl : v.length = t := by
    rw [← Sve, Multiset.length_sort]
    exact Sv.2
  have hrow := partitionRowLen_eq_of_parts_eq p (u.map (fun x => k + e * x))
    (v.map (fun x => a + e * x)) c hp (by simp) (by
      rintro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      rw [← Sve, Multiset.mem_sort] at hi
      have := Nat.mul_le_mul_left e (Nat.le_of_lt_succ (mem_range.mp (mem_sym_iff.mp hSv i hi)))
      omega) (fun x hx => (smalls_lt hjm hc x hx).2.le.trans (by omega))
  rw [List.length_map, hul] at hrow
  have hcol : partitionColLen p m = d + t + 1 + t := by
    rw [partitionColLen, hp, shapeParts_filter hjm hma (by omega) _ hz]
    simp [largeRows, hul, hvl]
    omega
  have hcard : p.parts.card ≤ n := by
    simpa [p.parts_sum] using
      (Multiset.card_nsmul_le_sum (s := p.parts) (a := 1) (fun _ hx => p.parts_pos hx))
  have hcolle : partitionColLen p m ≤ p.parts.card := Multiset.card_le_card (Multiset.filter_le _ _)
  have hparts : ∀ x ∈ p.parts, x % e = 1 % e := by
    intro x hx
    apply mod_of_exists
    rw [hp] at hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · simp only [largeRows, Multiset.mem_coe, List.mem_append, List.mem_cons, List.mem_map] at hx
      rcases hx with ⟨i, _, rfl⟩ | rfl | ⟨i, _, rfl⟩
      · exact ⟨j + D + i, by rw [hk, ha]; ring⟩
      · exact ⟨j + D, by rw [hk, ha]; ring⟩
      · exact ⟨j + i, by rw [ha]; ring⟩
    · obtain ⟨i, _, rfl⟩ := smalls_bound hc x hx
      exact ⟨i, rfl⟩
  refine mem_filter.mpr ⟨mem_univ _, hparts, ⟨d + t + 1, mem_filter.mpr
    ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ⟨by omega, hm, hrow.ge.trans' (by omega), ?_⟩, hrow⟩⟩⟩
  rw [partitionHookLength, hrow, hcol]
  omega

private theorem shapes_inj {n e m k a d D j : ℕ} (he : 1 ≤ e) (hjm : e * j + 1 < m + e)
    (hma : m ≤ a) (hk : k = a + e * D) {z z' : Shape}
    (hz : z ∈ shapes n e d D j) (hz' : z' ∈ shapes n e d D j)
    (heq : shapeParts e a k z = shapeParts e a k z') : z = z' := by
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
  have el := congrArg (Multiset.filter (m ≤ ·)) heq
  rw [shapeParts_filter hjm hma (by omega) _ hz,
    shapeParts_filter hjm hma (by omega) _ hz'] at el
  have hl := List.Perm.eq_of_pairwise' (largeRows_sorted hk hu hv) (largeRows_sorted hk hu' hv')
    (Multiset.coe_eq_coe.mp el)
  have hlen := congrArg List.length hl
  simp only [largeRows, List.length_append, List.length_cons, List.length_map,
    hul, hvl, hu'l, hv'l] at hlen
  have et : t = t' := by omega
  cases et
  have hlu : (u.map (fun x => k + e * x)).length = (u'.map (fun x => k + e * x)).length := by
    simp [hul, hu'l]
  obtain ⟨eu, ev⟩ := List.append_inj hl hlu
  have inj (b : ℕ) : Function.Injective (List.map (fun x => b + e * x) : List ℕ → List ℕ) :=
    List.map_injective_iff.mpr fun x y hxy =>
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < e) (by omega)
  have ec : c = c' := by
    change (↑(largeRows e a k (u, v)) : Multiset ℕ) + c = ↑(largeRows e a k (u', v')) + c' at heq
    rw [el] at heq
    exact add_left_cancel heq
  rw [show u = u' from inj k eu, show v = v' from inj a (List.cons.inj ev).2, ec]

private theorem weighted_shapes (n e a k d D j : ℕ) :
    ∑ z ∈ shapes n e d D j, (X : ℚ⟦X⟧) ^ (shapeParts e a k z).sum =
      ∑ t ∈ range (n + 1), X ^ ((d + t + 1) * k + t * a) *
        gaussBinom (X ^ e) (d + t + n) n * gaussBinom (X ^ e) (t + D) D *
        (∑ c ∈ smalls n e j, X ^ c.sum) := by
  unfold shapes
  rw [← sum_sigma' _ _ (fun (t : ℕ) z => (X : ℚ⟦X⟧) ^ (shapeParts e a k ⟨t, z⟩).sum)]
  apply sum_congr rfl
  intro t _
  simp only [sum_product, shapeParts, Multiset.sum_add, Multiset.sum_coe]
  simp_rw [pow_add, ← mul_sum]
  simp_rw [← sum_mul]
  congr 1
  rw [← sum_sort_sym_pow_sum_eq_gaussBinom ((X : ℚ⟦X⟧) ^ e) (d + t) n,
    ← sum_sort_sym_pow_sum_eq_gaussBinom ((X : ℚ⟦X⟧) ^ e) t D]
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
  ring

/-- A part `x = e * i' + 1` at least `b = e * i + 1` is `b + e * i''` for some `i''`. -/
private theorem exists_step_of_le {e b x : ℕ} (he : 1 ≤ e) (hb : ∃ i, b = e * i + 1)
    (hx : ∃ i, x = e * i + 1) (hbx : b ≤ x) : ∃ i, x = b + e * i := by
  obtain ⟨i, rfl⟩ := hb
  obtain ⟨i', rfl⟩ := hx
  have hle : i ≤ i' := Nat.le_of_mul_le_mul_left (by omega) (by omega : 0 < e)
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact ⟨c, by ring⟩

private theorem exists_shape {n e m k a d D j : ℕ} {h : ℤ}
    (he : 1 ≤ e) (hm : 1 ≤ m) (hjm : e * j + 1 < m + e) (hma : m ≤ a) (ha : a = e * j + 1)
    (hk : k = a + e * D) (hd : (d : ℤ) = k - h - m)
    (p : n.Partition) (hp : p ∈ qualifying n e m k h) :
    ∃ z ∈ shapes n e d D j, p.parts = shapeParts e a k z := by
  obtain ⟨-, hpo', r, hr⟩ := mem_filter.mp hp
  have hpo (x : ℕ) (hx : x ∈ p.parts) : ∃ i, x = e * i + 1 :=
    exists_of_mod he (p.parts_pos hx) (hpo' x hx)
  obtain ⟨hrn, hhook, hrk⟩ := mem_filter.mp hr
  obtain ⟨hr, _, _, he'⟩ := hhook
  rw [partitionHookLength, hrk] at he'
  let L := p.parts.filter (m ≤ ·)
  let c := p.parts.filter (· < m)
  have hsplit : L + c = p.parts := by
    simpa only [not_le] using Multiset.filter_add_not (m ≤ ·) p.parts
  let l := L.sort (· ≥ ·)
  have hl : (↑l : Multiset ℕ) = L := Multiset.sort_eq ..
  have hlen : r ≤ l.length := by
    have hcol := le_partitionColLen_of_le_partitionRowLen p hm (by omega : m ≤ partitionRowLen p r)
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
  have hui : u.length = i := List.length_take.trans (Nat.min_eq_left hi.le)
  have hur : u.length + 1 = r := by dsimp [i] at hui; omega
  have hcb (x) (hx : x ∈ c) : x ≤ b := by
    have hbl : b ∈ L := by rw [← hl, ← hl']; simp
    have hbm : m ≤ b := Multiset.of_mem_filter hbl
    have hx' : x ∈ p.parts.filter (fun y => y < m) := hx
    have hxm : x < m := (Multiset.mem_filter.mp hx').2
    omega
  have hb := partitionRowLen_eq_of_parts_eq p u v c hparts hub hvb hcb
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
  have hvn : v.length ≤ n := by
    rw [← hl, ← hl'] at hpn
    simp only [Multiset.coe_card, List.length_append, List.length_cons] at hpn
    omega
  have hmem (x) (hx : x ∈ u ∨ x ∈ v) : x ∈ p.parts := by
    rw [hparts]
    simp only [Multiset.mem_add, Multiset.mem_coe, List.mem_append, List.mem_cons]
    rcases hx with hx | hx
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr (Or.inr hx))
  have hlow (x) (hx : x ∈ v) : a ≤ x := by
    have hxL : x ∈ L := by rw [← hl, ← hl']; simp [hx]
    have hxm : m ≤ x := Multiset.of_mem_filter hxL
    obtain ⟨i', hi'⟩ := hpo x (hmem x (Or.inr hx))
    have h1 : e * j < e * (i' + 1) := by rw [Nat.mul_succ]; omega
    have h2 := Nat.mul_le_mul_left e (Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left h1))
    omega
  let upper := u.map (fun x => (x - k) / e)
  let lower := v.map (fun x => (x - a) / e)
  have hu : upper ∈ ((range (n + 1)).sym (d + v.length)).image (fun z => z.1.sort (· ≥ ·)) := by
    let U : Sym ℕ (d + v.length) := ⟨↑upper, by simpa [upper] using hud⟩
    refine mem_image.mpr ⟨U, mem_sym_iff.mpr ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have hyn : y ≤ n := Nat.Partition.le_of_mem_parts (hmem y (Or.inl hy))
      have := Nat.div_le_self (y - k) e
      exact mem_range.mpr (by omega)
    · exact List.Perm.eq_of_pairwise' (Multiset.pairwise_sort U.1 _)
        (hus.map _ (fun _ _ hxy => Nat.div_le_div_right (by omega)))
        (Multiset.coe_eq_coe.mp (Multiset.sort_eq U.1 _))
  have hv : lower ∈ ((range (D + 1)).sym v.length).image (fun z => z.1.sort (· ≥ ·)) := by
    let V : Sym ℕ v.length := ⟨↑lower, by simp [lower]⟩
    refine mem_image.mpr ⟨V, mem_sym_iff.mpr ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have := (hvb y hy).trans hb.ge
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_of_le_mul (by omega)))
    · exact List.Perm.eq_of_pairwise' (Multiset.pairwise_sort V.1 _)
        (hvs.map _ (fun _ _ hxy => Nat.div_le_div_right (by omega)))
        (Multiset.coe_eq_coe.mp (Multiset.sort_eq V.1 _))
  have hc : c ∈ smalls n e j := by
    apply mem_smalls n e j he
    · intro x hx
      have hxp : x ∈ p.parts := Multiset.mem_of_mem_filter hx
      have hx' : x ∈ p.parts.filter (fun y => y < m) := hx
      have hxm : x < m := (Multiset.mem_filter.mp hx').2
      obtain ⟨i', rfl⟩ := hpo x hxp
      exact ⟨i', Nat.lt_of_mul_lt_mul_left (by omega : e * i' < e * j), rfl⟩
    · intro x
      exact (Multiset.count_le_card x c).trans
        ((Multiset.card_le_card (Multiset.filter_le _ _)).trans hcard)
  have unshift (w : List ℕ) (b : ℕ) (hw : ∀ x ∈ w, ∃ i, x = b + e * i) :
      (w.map (fun x => (x - b) / e)).map (fun x => b + e * x) = w := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id w]
    apply List.map_congr_left
    intro x hx
    obtain ⟨i, rfl⟩ := hw x hx
    simp [Nat.mul_div_cancel_left i (by omega : 0 < e)]
  have hkstep : ∃ i, k = e * i + 1 := ⟨j + D, by rw [hk, ha]; ring⟩
  refine ⟨⟨v.length, (upper, lower), c⟩, mem_shapes.mpr ⟨hvn, hu, hv, hc⟩, ?_⟩
  change p.parts = ↑(upper.map (fun x => k + e * x) ++ k :: lower.map (fun x => a + e * x)) + c
  rw [show upper.map (fun x => k + e * x) = u from unshift u k
    (fun x hx => exists_step_of_le he hkstep (hpo x (hmem x (Or.inl hx)))
      (hb.le.trans (hub x hx))),
    show lower.map (fun x => a + e * x) = v from unshift v a
    (fun x hx => exists_step_of_le he ⟨j, ha⟩ (hpo x (hmem x (Or.inr hx))) (hlow x hx)), hb]
  exact hparts

private theorem count_shapes (n e m k a d D j : ℕ) (h : ℤ)
    (he : 1 ≤ e) (hm : 1 ≤ m) (hjm : e * j + 1 < m + e) (hma : m ≤ a) (ha : a = e * j + 1)
    (hk : k = a + e * D) (hd : (d : ℤ) = k - h - m) :
    ((qualifying n e m k h).card : ℚ) =
      coeff n (∑ z ∈ shapes n e d D j, (X : ℚ⟦X⟧) ^ (shapeParts e a k z).sum) := by
  let S := (shapes n e d D j).filter (fun z => n = (shapeParts e a k z).sum)
  let assemble (z : Shape) (hz : z ∈ S) : n.Partition :=
    ⟨shapeParts e a k z, fun hx => shapeParts_pos (by omega) (by omega) z (mem_filter.mp hz).1 _ hx,
      (mem_filter.mp hz).2.symm⟩
  have hcard : S.card = (qualifying n e m k h).card := by
    apply card_bij assemble
    · rintro ⟨t, ⟨u, v⟩, c⟩ hz
      exact qualifies_of_shape hm hjm hma ha hk hd (mem_filter.mp hz).1 _ rfl
    · intro z hz z' hz' hzz
      exact shapes_inj he hjm hma hk (mem_filter.mp hz).1 (mem_filter.mp hz').1
        (congrArg Nat.Partition.parts hzz)
    · intro p hp
      obtain ⟨z, hz, hpz⟩ := exists_shape he hm hjm hma ha hk hd p hp
      have hn := p.parts_sum
      rw [hpz] at hn
      exact ⟨z, mem_filter.mpr ⟨hz, hn.symm⟩, Nat.Partition.ext hpz.symm⟩
  rw [← hcard, map_sum]
  simpa only [coeff_X_pow] using (sum_boole (R := ℚ)
    (fun z : Shape => n = (shapeParts e a k z).sum) (shapes n e d D j)).symm

end card_fixedColumnHook_part_progression

@[expose] public section

open PowerSeries MathlibExt card_fixedColumnHook_part_progression

/-- **Fixed column hooks from a part of size $k$, parts in an arithmetic progression.** Let
$e \ge 1$, $n$, $m \ge 1$, $j$, $D$ and $d$ be natural numbers with $e j + 1 < m + e$ and
$m \le e j + 1$, put $a = e j + 1$ and $k = a + e D$, and let $h$ be an integer with
$d = k - h - m$. Thus $a$ is the least positive integer congruent to $1$ modulo $e$ that is at
least $m$, and the positive integers below $m$ congruent to $1$ modulo $e$ are the $e i + 1$ with
$i < j$.
For a partition $\lambda$, write $\lambda_r$ for its $r$-th largest part ($0$ if it has fewer
than $r$ parts), $\lambda'_m$ for the number of its parts that are at least $m$, and
$h_{r,m}(\lambda) = \lambda_r + \lambda'_m - r - m + 1$ for the hook length of the square $(r, m)$.
The partition $\lambda$ has an $h$-fixed hook in column $m$ at row $r$ when $r \ge 1$,
$m \le \lambda_r$ and $h_{r,m}(\lambda) = r + h$.
The number of partitions $\lambda$ of $n$ all of whose parts are congruent to $1$ modulo $e$ and
that have an $h$-fixed hook in column $m$ at some row $r \le n$ with $\lambda_r = k$ equals the
coefficient of $q^n$ in
$$
\sum_{t=0}^{n} \frac{q^{(d+t+1)k + t a}}{(q^e;q^e)_{d+t} \prod_{i<j} (1 - q^{e i + 1})}
\binom{t+D}{D}_{q^e},
$$
where $(q^e;q^e)_s = \prod_{i=1}^{s} (1 - q^{e i})$ and $\binom{a}{b}_{q^e}$ is the Gaussian
binomial coefficient in $q^e$.

In the $t$-th term the hook sits in row $d + t + 1$, with $t$ rows of length between $m$ and $k$
below it. The step $e = 1$, all partitions, is Theorem 7 of the source, and the step $e = 2$,
partitions into odd parts, is its Theorem 8 as corrected per its proof, after reindexing (see
`fixedColumnHook_part_odd_genFun`); the source treats only these two steps, and the general step
is derived here.

Source: Philip Cuthbertson, *Fixed Hooks in Arbitrary Columns of Partitions*, INTEGERS 25
(2025), Article A28, Theorems 7 and 8 (`integers-2025-A28-thm-7`, `integers-2025-A28-thm-8`);
the general step is derived here. -/
public theorem card_fixedColumnHook_part_progression (n e m k j D d : ℕ) (h : ℤ) (he : 1 ≤ e)
    (hm : 1 ≤ m) (hjm : e * j + 1 < m + e) (hma : m ≤ e * j + 1) (hk : k = e * j + 1 + e * D)
    (hd : (d : ℤ) = k - h - m) :
    (((Finset.univ : Finset n.Partition).filter (fun p =>
        (∀ x ∈ p.parts, x % e = 1 % e) ∧
        ((Finset.Icc 1 n).filter (fun s =>
          IsFixedColumnHook p m s h ∧ partitionRowLen p s = k)).Nonempty)).card : ℚ) =
      coeff n (∑ t ∈ Finset.range (n + 1),
        X ^ ((d + t + 1) * k + t * (e * j + 1)) *
          (qPochFin ((X : ℚ⟦X⟧) ^ e) (d + t) *
            ∏ i ∈ Finset.range j, (1 - X ^ (e * i + 1)))⁻¹ *
          gaussBinom (X ^ e) (t + D) D) := by
  change ((qualifying n e m k h).card : ℚ) = _
  rw [count_shapes n e m k (e * j + 1) d D j h he hm hjm hma rfl hk hd, weighted_shapes,
    map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [coeff_smalls_stable n e j he]
  rw [mul_right_comm _ (gaussBinom (X ^ e) (d + t + n) n),
    mul_right_comm _ (gaussBinom (X ^ e) (d + t + n) n), coeff_mul_gaussBinom_X_pow e (d + t) n he]
  congr 1
  rw [PowerSeries.mul_inv_rev]
  ring

/-- **Generating function for fixed column hooks from a part of size $k$.** Let $n$, $m \ge 1$
and $k \ge m$ be natural numbers and let $h$ be an integer with $h + m \le k$.
For a partition $\lambda$, write $\lambda_r$ for its $r$-th largest part ($0$ if it has fewer
than $r$ parts), $\lambda'_m$ for the number of its parts that are at least $m$, and
$h_{r,m}(\lambda) = \lambda_r + \lambda'_m - r - m + 1$ for the hook length of the square $(r, m)$.
The partition $\lambda$ has an $h$-fixed hook in column $m$ at row $r$ when $r \ge 1$,
$m \le \lambda_r$ and $h_{r,m}(\lambda) = r + h$.
The number of partitions $\lambda$ of $n$ that have an $h$-fixed hook in column $m$ at some row
$r \le n$ with $\lambda_r = k$ equals the coefficient of $q^n$ in
$$
\sum_{s=0}^{n} \frac{q^{s(k+m) + k(k-h-m+1)}}{(q;q)_{s+k-h-m} (q;q)_{m-1}}
\binom{s+k-m}{k-m}_q,
$$
where $(q;q)_j = \prod_{i=1}^{j} (1 - q^i)$ and $\binom{a}{b}_q$ is the Gaussian binomial
coefficient.

The $s$-th term has no monomial below $q^s$, so this is also the coefficient of $q^n$ in the
sum over all $s \ge 0$. The $s$-th term of that sum is the term with index $s + k - h - m + 1$
of the source's first form
$$
\sum_{s \ge k-h-m+1} \frac{q^{s(k+m) + m(h-k+m-1)}}{(q;q)_{s-1} (q;q)_{m-1}}
\binom{s+h-1}{k-m}_q,
$$
whose lower limit $k - h - m + 1$ is a positive row index.

Source: Philip Cuthbertson, *Fixed Hooks in Arbitrary Columns of Partitions*, INTEGERS 25
(2025), Article A28, Theorem 7 (`integers-2025-A28-thm-7`). -/
public theorem fixedColumnHook_part_genFun (n m k : ℕ) (h : ℤ) (hm : 1 ≤ m)
    (hmk : m ≤ k) (hh : h + m ≤ k) :
    (((Finset.univ : Finset n.Partition).filter (fun p =>
        ((Finset.Icc 1 n).filter (fun s =>
          IsFixedColumnHook p m s h ∧ partitionRowLen p s = k)).Nonempty)).card : ℚ) =
      coeff n (∑ s ∈ Finset.range (n + 1),
        X ^ ((s : ℤ) * (k + m) + k * (k - h - m + 1)).toNat *
          (qPochFin (X : ℚ⟦X⟧) ((s : ℤ) + k - h - m).toNat * qPochFin X (m - 1))⁻¹ *
          gaussBinom X (s + k - m) (k - m)) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = k - h - m := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  have hc := card_fixedColumnHook_part_progression n 1 m k (m - 1) (k - m) d h le_rfl hm
    (by omega) (by omega) (by omega) hd
  have hset : ((Finset.univ : Finset n.Partition).filter (fun p =>
      (∀ x ∈ p.parts, x % 1 = 1 % 1) ∧
      ((Finset.Icc 1 n).filter (fun s =>
        IsFixedColumnHook p m s h ∧ partitionRowLen p s = k)).Nonempty)) =
      (Finset.univ : Finset n.Partition).filter (fun p =>
        ((Finset.Icc 1 n).filter (fun s =>
          IsFixedColumnHook p m s h ∧ partitionRowLen p s = k)).Nonempty) :=
    Finset.filter_congr fun p _ => and_iff_right fun x _ => by rw [Nat.mod_one, Nat.mod_one]
  rw [hset] at hc
  rw [hc, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  have hden : (s : ℤ) + k - h - m = ((d + s : ℕ) : ℤ) := by omega
  have hexp : (s : ℤ) * (k + m) + k * (k - h - m + 1) =
      (((d + s + 1) * k + s * m : ℕ) : ℤ) := by
    push_cast
    linear_combination (-(k : ℤ)) * hd
  have hq : ∏ i ∈ Finset.range (m - 1), (1 - (X : ℚ⟦X⟧) ^ (1 * i + 1)) = qPochFin X (m - 1) := by
    simp [qPochFin]
  rw [hexp, hden, Int.toNat_natCast, Int.toNat_natCast, show s + k - m = s + (k - m) by omega,
    show 1 * (m - 1) + 1 = m by omega, hq, pow_one]

end

end MetaMathlibExt
