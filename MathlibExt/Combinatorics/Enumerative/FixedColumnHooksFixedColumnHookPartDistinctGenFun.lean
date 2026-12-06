/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FixedColumnHooks

/-!
# Fixed column hooks from a part of size $k$ in distinct partitions

The number of partitions of $n$ into distinct parts with an $h$-fixed hook in
column $m$ arising from a part of size $k$ is the coefficient of $q^n$ in an
explicit $q$-series. The proof cuts each qualifying partition at the hook row:
with $s$ the number of rows below the hook row whose parts are at least $m$,
and $d = k - m + 1 - h$, removing a staircase and the base $k + 1$ from the
rows above (inverse of `shiftUp`) leaves a partition in a box with
$s + d - 1 = s + k - h - m$ rows; its width does not matter through degree $n$,
so it gives $1/(q;q)_{s+k-h-m}$ via `coeff_box_stable`, the rows below inside
the column give a Gaussian binomial coefficient, and the short rows give a
finite product. The main result is `fixedColumnHook_part_distinct_genFun`.

Reference: Philip Cuthbertson, *Fixed Hooks in Arbitrary Columns of Partitions*,
INTEGERS 25 (2025), Article A28, Theorem 9.
-/

namespace MetaMathlibExt
namespace fixedColumnHook_part_distinct_genFun

open Finset PowerSeries MathlibExt

/-- Add a staircase and a base to a weakly decreasing list. -/
private def shiftUp : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: u, c => (x + c + u.length) :: shiftUp u c

private theorem length_shiftUp (u : List ℕ) (c : ℕ) :
    (shiftUp u c).length = u.length := by
  induction u with
  | nil => rfl
  | cons x u ih => simp [shiftUp, ih]

private theorem choose_two_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  cases n with
  | zero => decide
  | succ n =>
      have h : (n + 1 + 1).choose 2 = (n + 1).choose 1 + (n + 1).choose 2 :=
        Nat.choose_succ_succ _ _
      rw [h, Nat.choose_one_right]
      exact Nat.add_comm _ _

private theorem sum_shiftUp (u : List ℕ) (c : ℕ) :
    (shiftUp u c).sum = u.sum + u.length * c + u.length.choose 2 := by
  induction u with
  | nil => simp [shiftUp]
  | cons x u ih =>
      simp only [shiftUp, List.sum_cons, List.length_cons, ih, choose_two_succ]
      ring

private theorem mem_shiftUp_lower (v : List ℕ) (c y : ℕ) (hy : y ∈ shiftUp v c) :
    c ≤ y := by
  induction v generalizing y with
  | nil => simp [shiftUp] at hy
  | cons x u ih =>
      simp only [shiftUp, List.mem_cons] at hy
      rcases hy with rfl | hy
      · omega
      · exact ih y hy

private theorem mem_shiftUp_upper (v : List ℕ) (c y : ℕ) (hy : y ∈ shiftUp v c) :
    ∃ z ∈ v, y + 1 ≤ z + c + v.length := by
  induction v generalizing y with
  | nil => simp [shiftUp] at hy
  | cons x u ih =>
      simp only [shiftUp, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact ⟨x, List.mem_cons.mpr (Or.inl rfl), by simp only [List.length_cons]; omega⟩
      · obtain ⟨z, hz, hle⟩ := ih y hy
        exact ⟨z, List.mem_cons.mpr (Or.inr hz),
          by simp only [List.length_cons] at hle ⊢; omega⟩

private theorem pairwise_shiftUp (u : List ℕ) (c : ℕ) (h : u.Pairwise (· ≥ ·)) :
    (shiftUp u c).Pairwise (· > ·) := by
  revert h
  induction u with
  | nil => intro _; simp [shiftUp]
  | cons x u ih =>
      intro h
      simp only [shiftUp, List.pairwise_cons] at h ⊢
      obtain ⟨hrel, htail⟩ := h
      refine ⟨?_, ih htail⟩
      intro y hy
      obtain ⟨z, hz, hle⟩ := mem_shiftUp_upper u c y hy
      have hzx : z ≤ x := hrel z hz
      omega

/-- Remove a staircase and a base from a strictly decreasing list. -/
private def unshiftUp : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: w, c => (x - (c + w.length)) :: unshiftUp w c

private theorem length_unshiftUp (w : List ℕ) (c : ℕ) :
    (unshiftUp w c).length = w.length := by
  induction w with
  | nil => rfl
  | cons x w ih => simp [unshiftUp, ih]

private theorem getElem_unshiftUp (w : List ℕ) (c i : ℕ) (hi : i < w.length) :
    (unshiftUp w c)[i]'(by rwa [length_unshiftUp]) =
      w[i] - (c + (w.length - 1 - i)) := by
  induction w generalizing i with
  | nil => simp at hi
  | cons x w ih =>
      cases i with
      | zero => simp only [unshiftUp, List.getElem_cons_zero, List.length_cons]; congr 1
      | succ i =>
          have hi' : i < w.length := by simp only [List.length_cons] at hi; omega
          simp only [unshiftUp, List.getElem_cons_succ, List.length_cons]
          rw [ih i hi']
          congr 1
          omega

private theorem chain_gt (w : List ℕ) (h : w.Pairwise (· > ·)) (i j : ℕ)
    (hi : i < w.length) (hj : j < w.length) (hij : i ≤ j) :
    w[j] + (j - i) ≤ w[i] := by
  have key : ∀ (j : ℕ) (_ : i ≤ j) (hj : j < w.length),
      w[j]'hj + (j - i) ≤ w[i]'hi := by
    intro j hij
    induction j, hij using Nat.le_induction with
    | base => intro hj; have e : w[i]'hj = w[i]'hi := rfl; omega
    | succ j hij ih =>
        intro hj1
        have hj' : j < w.length := by omega
        have hstep : w[j]'hj' > w[j + 1]'hj1 :=
          List.pairwise_iff_getElem.mp h j (j + 1) hj' hj1 (by omega)
        have ih' := ih hj'
        omega
  exact key j hij hj

private theorem pairwise_unshiftUp (w : List ℕ) (c : ℕ) (h : w.Pairwise (· > ·)) :
    (unshiftUp w c).Pairwise (· ≥ ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [length_unshiftUp] at hi hj
  rw [getElem_unshiftUp w c i hi, getElem_unshiftUp w c j hj]
  have hchain := chain_gt w h i j hi hj hij.le
  omega

private theorem shiftUp_unshiftUp (w : List ℕ) (c : ℕ) (h : w.Pairwise (· > ·))
    (hlo : ∀ y ∈ w, c ≤ y) : shiftUp (unshiftUp w c) c = w := by
  revert h hlo
  induction w with
  | nil => intro _ _; rfl
  | cons x w ih =>
      intro h hlo
      have hlen : w.length < (x :: w).length := by simp
      have hlast_mem : (x :: w)[w.length]'(by simp) ∈ (x :: w) :=
        List.getElem_mem _
      have hlast_ge : c ≤ (x :: w)[w.length]'(by simp) := hlo _ hlast_mem
      have hchain := chain_gt (x :: w) h 0 w.length (by simp) (by simp) (Nat.zero_le _)
      simp only [List.getElem_cons_zero, Nat.sub_zero] at hchain
      have hx : c + w.length ≤ x := by omega
      have hhead : (x - (c + w.length)) + c + w.length = x := by omega
      have ihtail := ih (List.pairwise_cons.mp h).2
        (fun y hy => hlo y (List.mem_cons.mpr (Or.inr hy)))
      simp only [unshiftUp, shiftUp, length_unshiftUp, hhead, ihtail]

private theorem unshift_shiftUp (u : List ℕ) (c : ℕ) :
    unshiftUp (shiftUp u c) c = u := by
  induction u with
  | nil => rfl
  | cons x u ih =>
      simp only [shiftUp, unshiftUp, length_shiftUp, ih]
      congr 1
      omega

private theorem unshiftUp_mem_le (w : List ℕ) (c z : ℕ) (hz : z ∈ unshiftUp w c) :
    ∃ y ∈ w, z ≤ y := by
  revert hz
  induction w with
  | nil => intro hz; simp [unshiftUp] at hz
  | cons x w ih =>
      intro hz
      simp only [unshiftUp, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ⟨x, List.mem_cons.mpr (Or.inl rfl), by omega⟩
      · obtain ⟨y, hy, hle⟩ := ih hz
        exact ⟨y, List.mem_cons.mpr (Or.inr hy), hle⟩

private theorem pairwise_ge_all_le_head (l : List ℕ) (h : l.Pairwise (· ≥ ·))
    (z : ℕ) (hz : z ∈ l) : z ≤ l.head (List.ne_nil_of_mem hz) := by
  revert h hz
  induction l with
  | nil => intro h hz; simp at hz
  | cons x l ih =>
      intro h hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact le_rfl
      · change z ≤ x
        exact (List.pairwise_cons.mp h).1 z hz

private def prepend (a : ℕ) : List ℕ ↪ List ℕ where
  toFun := List.cons a
  inj' := fun {_ _} e => (List.cons.inj e).2

private theorem prepend_apply (a : ℕ) (l : List ℕ) : prepend a l = a :: l := rfl

/-- Decreasing row lists in a rectangle, including padding by zeros. -/
private def box : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | r + 1, 0 => {List.replicate (r + 1) 0}
  | r + 1, w + 1 => box (r + 1) w ∪
      (box r (w + 1)).map (prepend (w + 1))

private theorem mem_box (r w : ℕ) (l : List ℕ) :
    l ∈ box r w ↔ l.length = r ∧ l.Pairwise (· ≥ ·) ∧ ∀ x ∈ l, x ≤ w := by
  induction r generalizing w l with
  | zero => cases l <;> simp [box]
  | succ r ihr =>
    induction w generalizing l with
    | zero =>
      simp only [box, mem_singleton]
      constructor
      · rintro rfl
        simp [List.pairwise_replicate]
      · rintro ⟨hl, _, hm⟩
        exact List.eq_replicate_iff.mpr ⟨hl, fun x hx => Nat.le_zero.mp (hm x hx)⟩
    | succ w ihw =>
      cases l with
      | nil => simp [box, ihw, prepend_apply]
      | cons a l =>
        simp only [box, mem_union, ihw, mem_map, prepend_apply, List.cons.injEq,
          List.length_cons, Nat.succ.injEq, List.pairwise_cons, List.forall_mem_cons]
        constructor
        · rintro (⟨hl, hs, ha, hb⟩ | ⟨t, ht, e, rfl⟩)
          · exact ⟨hl, hs, by omega, fun x hx => (hb x hx).trans (by omega)⟩
          · obtain ⟨hl, hs, hb⟩ := (ihr _ _).mp ht
            exact ⟨hl, ⟨by simpa [← e] using hb, hs⟩, by omega, hb⟩
        · rintro ⟨hl, ⟨ha, hs⟩, haw, hb⟩
          by_cases e : a = w + 1
          · exact Or.inr ⟨l, (ihr _ _).mpr ⟨hl, hs, hb⟩, e.symm, rfl⟩
          · exact Or.inl ⟨hl, ⟨ha, hs⟩, by omega, fun x hx => (ha x hx).trans (by omega)⟩

private theorem sum_box (r w : ℕ) :
    ∑ l ∈ box r w, (X : ℚ⟦X⟧) ^ l.sum = gaussBinom X (r + w) w := by
  induction r generalizing w with
  | zero => simp [box]
  | succ r ihr =>
    induction w with
    | zero => simp [box, List.sum_replicate]
    | succ w ihw =>
      rw [box, sum_union, sum_map, show r + 1 + (w + 1) = (r + 1 + w) + 1 by omega,
        gaussBinom_succ_succ]
      · simp only [prepend_apply, List.sum_cons, pow_add, ← mul_sum, ihr, ihw,
          show r + (w + 1) = r + 1 + w by omega]
      · refine disjoint_left.mpr fun l hl hmap => ?_
        obtain ⟨t, _, rfl⟩ := mem_map.mp hmap
        have := ((mem_box _ _ _).mp hl).2.2 (w + 1) List.mem_cons_self
        omega

/-- An upper width bound of `n` is invisible through degree `n`. -/
private theorem coeff_box_stable (r n : ℕ) (f : ℚ⟦X⟧) :
    coeff n (f * gaussBinom X (r + n) n) = coeff n (f * (qPochFin X r)⁻¹) := by
  let I : Ideal ℚ⟦X⟧ := Ideal.span {(X : ℚ⟦X⟧) ^ (n + 1)}
  let F := Ideal.Quotient.mk I
  have hx : F X ^ (n + 1) = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have htail : F (qPochFin X (r + n)) = F (qPochFin X n) := by
    induction r with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_add, qPochFin_succ, map_mul, ih, map_sub, map_one, map_pow,
        pow_eq_zero_of_le (show n + 1 ≤ i + n + 1 by omega) hx, sub_zero, mul_one]
  have hg := gaussBinom_mul_qPochFin_mul_qPochFin (X : ℚ⟦X⟧) (r + n) n (by omega)
  simp only [Nat.add_sub_cancel] at hg
  have hu (j : ℕ) := PowerSeries.mul_inv_cancel (qPochFin (X : ℚ⟦X⟧) j)
    (by simp [qPochFin, map_prod])
  have he : F (gaussBinom X (r + n) n) = F ((qPochFin X r)⁻¹) := by
    have e := congrArg F hg
    rw [map_mul, map_mul, htail] at e
    have hn := map_mul_eq_one F (hu n)
    have hr := map_mul_eq_one F (hu r)
    apply left_inv_eq_right_inv _ hr
    apply (IsUnit.of_mul_eq_one _ hn).mul_right_cancel
    rwa [one_mul, mul_right_comm]
  have e : F (f * gaussBinom X (r + n) n) = F (f * (qPochFin X r)⁻¹) := by
    rw [map_mul, map_mul, he]
  have hd := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp e)
  simpa only [map_sub, sub_eq_zero] using X_pow_dvd_iff.mp hd n (by omega)

/-- Read a row of the sorted list using the definition by column lengths. -/
private theorem row_at {n a : ℕ} (p : n.Partition) (u v : List ℕ)
    (hp : p.parts = ↑(u ++ a :: v)) (hu : ∀ x ∈ u, a ≤ x) (hv : ∀ x ∈ v, x ≤ a) :
    partitionRowLen p (u.length + 1) = a := by
  have han : a ≤ n := Nat.Partition.le_of_mem_parts (p := p) (by simp [hp])
  have cols : ((Icc 1 n).filter (fun j => u.length + 1 ≤ partitionColLen p j)) = Icc 1 a := by
    ext j
    simp only [mem_filter, mem_Icc]
    unfold partitionColLen
    rw [hp, Multiset.filter_coe, Multiset.coe_card, List.filter_append, List.length_append]
    by_cases hj : j ≤ a
    · have e : u.filter (fun b => decide (j ≤ b)) = u :=
        List.filter_eq_self.mpr fun b hb => decide_eq_true (hj.trans (hu b hb))
      simp [e, hj, hj.trans han]
    · have e : v.filter (fun b => decide (j ≤ b)) = [] :=
        List.filter_eq_nil_iff.mpr fun b hb h => hj ((of_decide_eq_true h).trans (hv b hb))
      simp [hj, e, List.length_filter_le]
  rw [partitionRowLen, cols, Nat.card_Icc]
  omega

/-- Read a column length of a list assembled from an upper, middle and small part. -/
private theorem col_at {n a m : ℕ} (p : n.Partition) (U M S : List ℕ)
    (hp : p.parts = ↑(U ++ a :: (M ++ S)))
    (hU : ∀ x ∈ U, m ≤ x) (ha : m ≤ a) (hM : ∀ x ∈ M, m ≤ x)
    (hS : ∀ x ∈ S, x < m) :
    partitionColLen p m = U.length + 1 + M.length := by
  unfold partitionColLen
  rw [hp, Multiset.filter_coe, Multiset.coe_card]
  have eU : (U.filter fun b => decide (m ≤ b)) = U :=
    List.filter_eq_self.mpr fun b hb => decide_eq_true (hU b hb)
  have eM : (M.filter fun b => decide (m ≤ b)) = M :=
    List.filter_eq_self.mpr fun b hb => decide_eq_true (hM b hb)
  have eS : (S.filter fun b => decide (m ≤ b)) = [] :=
    List.filter_eq_nil_iff.mpr fun b hb h => not_le_of_gt (hS b hb) (of_decide_eq_true h)
  rw [List.filter_append,
    List.filter_cons_of_pos (p := fun b => decide (m ≤ b)) (decide_eq_true ha),
    List.filter_append, eU, eM, eS]
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

/-- The short rows contribute a finite product. -/
private theorem small_sum (m : ℕ) :
    ∑ S ∈ (Icc 1 (m - 1)).powerset, (X : ℚ⟦X⟧) ^ (∑ x ∈ S, x) =
      ∏ i ∈ Icc 1 (m - 1), (1 + X ^ i) := by
  have h := Finset.prod_add (fun i : ℕ => (X : ℚ⟦X⟧) ^ i) (fun _ => 1) (Icc 1 (m - 1))
  simp only [Finset.prod_const_one, mul_one] at h
  have e : ∀ S ∈ (Icc 1 (m - 1)).powerset,
      (X : ℚ⟦X⟧) ^ (∑ x ∈ S, x) = ∏ i ∈ S, X ^ i := by
    intro S _
    rw [Finset.prod_pow_eq_pow_sum]
  rw [Finset.sum_congr rfl e, ← h]
  apply prod_congr rfl
  intro i _
  exact add_comm _ _

private abbrev Shape := Σ _ : ℕ, List ℕ × List ℕ × Finset ℕ

/-- With `s` rows below the hook in the column there are `s + d - 1` rows above it. -/
private def shapes (n k m d : ℕ) : Finset Shape :=
  (range (k - m + 1)).sigma fun s =>
    box (s + d - 1) n ×ˢ (box s (k - m - s) ×ˢ (Icc 1 (m - 1)).powerset)

private theorem mem_shapes {n k m d s : ℕ} {u v : List ℕ} {S : Finset ℕ} :
    (⟨s, u, v, S⟩ : Shape) ∈ shapes n k m d ↔
      s ≤ k - m ∧ u ∈ box (s + d - 1) n ∧ v ∈ box s (k - m - s) ∧
        S ∈ (Icc 1 (m - 1)).powerset := by
  simp [shapes]

private def rows (k m : ℕ) (t : List ℕ × List ℕ × Finset ℕ) : List ℕ :=
  shiftUp t.1 (k + 1) ++ k :: (shiftUp t.2.1 m ++ t.2.2.sort (· ≥ ·))

private theorem rows_pos {k m : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k)
    (t : List ℕ × List ℕ × Finset ℕ) (hS : t.2.2 ⊆ Icc 1 (m - 1)) :
    ∀ x ∈ rows k m t, 1 ≤ x := by
  simp only [rows, List.mem_append, List.mem_cons, Finset.mem_sort]
  rintro x (hx | rfl | hx | hx)
  · have h2 := mem_shiftUp_lower _ _ _ hx; omega
  · omega
  · have h2 := mem_shiftUp_lower _ _ _ hx; omega
  · have h2 := hS hx
    simp only [Finset.mem_Icc] at h2
    omega

private theorem rows_sorted {k m s : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) (hskm : s ≤ k - m)
    {u v : List ℕ} {S : Finset ℕ}
    (huge : u.Pairwise (· ≥ ·)) (hvge : v.Pairwise (· ≥ ·))
    (hvle : ∀ x ∈ v, x ≤ k - m - s) (hS : S ⊆ Icc 1 (m - 1))
    (hvlen : v.length = s) :
    (rows k m (u, v, S)).Pairwise (· > ·) := by
  have hU : (shiftUp u (k + 1)).Pairwise (· > ·) := pairwise_shiftUp u (k + 1) huge
  have hM : (shiftUp v m).Pairwise (· > ·) := pairwise_shiftUp v m hvge
  have hSlow : (S.sort (· ≥ ·)).Pairwise (· > ·) :=
    ((Finset.pairwise_sort S (· ≥ ·)).and
      (Finset.sort_nodup S (· ≥ ·))).imp fun ⟨a, b⟩ => lt_of_le_of_ne a (Ne.symm b)
  have hkM : ∀ b ∈ shiftUp v m, b < k := by
    intro b hb
    obtain ⟨z, hz, hle⟩ := mem_shiftUp_upper v m b hb
    have hz2 := hvle z hz
    rw [hvlen] at hle
    omega
  have hMS : ∀ b ∈ shiftUp v m, ∀ c ∈ S.sort (· ≥ ·), b > c := by
    intro b hb c hc
    have hb2 := mem_shiftUp_lower v m b hb
    have hc2 := hS ((Finset.mem_sort _).mp hc)
    simp only [Finset.mem_Icc] at hc2
    omega
  have hkS : ∀ c ∈ S.sort (· ≥ ·), c < k := by
    intro c hc
    have hc2 := hS ((Finset.mem_sort _).mp hc)
    simp only [Finset.mem_Icc] at hc2
    omega
  have hk_all : ∀ b ∈ shiftUp v m ++ S.sort (· ≥ ·), k > b := by
    intro b hb
    simp only [List.mem_append] at hb
    rcases hb with hb | hb
    · exact hkM b hb
    · exact hkS b hb
  have hUcross : ∀ a ∈ shiftUp u (k + 1),
      ∀ b ∈ k :: (shiftUp v m ++ S.sort (· ≥ ·)), a > b := by
    intro a ha b hb
    have haU := mem_shiftUp_lower u (k + 1) a ha
    simp only [List.mem_cons, List.mem_append] at hb
    rcases hb with rfl | hb | hb
    · omega
    · have h1 := hkM b hb; omega
    · have h1 := hkS b hb; omega
  simp only [rows, List.pairwise_append, List.pairwise_cons]
  exact ⟨hU, ⟨hk_all, hM, hSlow, hMS⟩, hUcross⟩

private theorem rows_sum (k m : ℕ) (u v : List ℕ) (S : Finset ℕ) :
    (rows k m (u, v, S)).sum =
      (u.length * (k + 1) + u.length.choose 2) + k + (v.length * m + v.length.choose 2) +
        u.sum + v.sum + (∑ x ∈ S, x) := by
  have hS : (S.sort (· ≥ ·)).sum = ∑ x ∈ S, x := by
    rw [← Multiset.sum_coe, Finset.sort_eq]
    change Multiset.sum S.val = Multiset.sum (Multiset.map (fun x => x) S.val)
    rw [Multiset.map_id']
  simp only [rows, List.sum_append, List.sum_cons, sum_shiftUp, hS]
  ring

private theorem weighted_shapes (n k m d : ℕ) :
    ∑ t ∈ shapes n k m d, (X : ℚ⟦X⟧) ^ (rows k m t.2).sum =
      ∑ s ∈ range (k - m + 1),
        X ^ ((s + d - 1) * (k + 1) + (s + d - 1).choose 2 + k + (s * m + s.choose 2)) *
        gaussBinom X (s + d - 1 + n) n * gaussBinom X (s + (k - m - s)) (k - m - s) *
        ∏ i ∈ Icc 1 (m - 1), (1 + (X : ℚ⟦X⟧) ^ i) := by
  unfold shapes
  rw [← sum_sigma' _ _ (fun (_ : ℕ) (t : List ℕ × List ℕ × Finset ℕ) =>
    (X : ℚ⟦X⟧) ^ (rows k m t).sum)]
  apply sum_congr rfl
  intro s _
  rw [sum_product, ← sum_box, ← sum_box, ← small_sum, mul_assoc, mul_assoc, sum_mul,
    sum_mul, mul_sum]
  apply sum_congr rfl
  intro u hu
  rw [sum_product, mul_sum, mul_sum]
  apply sum_congr rfl
  intro v hv
  rw [mul_sum, mul_sum, mul_sum]
  apply sum_congr rfl
  intro S _
  rw [rows_sum, ((mem_box _ _ _).mp hu).1, ((mem_box _ _ _).mp hv).1, ← pow_add,
    ← pow_add, ← pow_add]
  congr 1
  ring

private def qualifying (n m k : ℕ) (h : ℤ) : Finset n.Partition :=
  (Nat.Partition.distincts n).filter fun p =>
    ((Icc 1 n).filter fun s => IsFixedColumnHook p m s h ∧ partitionRowLen p s = k).Nonempty

private theorem qualifies_of_shape {n k m d s : ℕ} {h : ℤ} (hm : 1 ≤ m) (hmk : m ≤ k)
    (hd : (d : ℤ) = k - m + 1 - h) (hh : h + m ≤ k) (hskm : s ≤ k - m)
    {u v : List ℕ} {SS : Finset ℕ}
    (hu : u ∈ box (s + d - 1) n) (hv : v ∈ box s (k - m - s))
    (hSS : SS ∈ (Icc 1 (m - 1)).powerset)
    (p : n.Partition) (hp : p.parts = ↑(rows k m (u, v, SS))) : p ∈ qualifying n m k h := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hulen, huge, -⟩ := (mem_box _ _ _).mp hu
  obtain ⟨hvlen, hvge, hvle⟩ := (mem_box _ _ _).mp hv
  have hSsub : SS ⊆ Icc 1 (m - 1) := Finset.mem_powerset.mp hSS
  have hsort := rows_sorted hm hmk hskm huge hvge hvle hSsub hvlen
  have hUlen : (shiftUp u (k + 1)).length = s + d - 1 := by rw [length_shiftUp, hulen]
  have hMlen : (shiftUp v m).length = s := by rw [length_shiftUp, hvlen]
  have hUge : ∀ x ∈ shiftUp u (k + 1), k ≤ x := fun x hx => by
    have h2 := mem_shiftUp_lower u (k + 1) x hx; omega
  have hMlt : ∀ x ∈ shiftUp v m, x ≤ k := fun x hx => by
    obtain ⟨z, hz, hle⟩ := mem_shiftUp_upper v m x hx
    have hz2 := hvle z hz
    rw [hvlen] at hle
    omega
  have hSlt : ∀ x ∈ SS.sort (· ≥ ·), x ≤ k := fun x hx => by
    have h2 := hSsub ((Finset.mem_sort _).mp hx)
    simp only [Finset.mem_Icc] at h2
    omega
  have hprest : ∀ x ∈ shiftUp v m ++ SS.sort (· ≥ ·), x ≤ k := fun x hx => by
    simp only [List.mem_append] at hx
    rcases hx with hx | hx
    · exact hMlt x hx
    · exact hSlt x hx
  have hp' : p.parts = ↑(shiftUp u (k + 1) ++ k :: (shiftUp v m ++ SS.sort (· ≥ ·))) := by
    simpa [rows] using hp
  have hrow := row_at p (shiftUp u (k + 1)) (shiftUp v m ++ SS.sort (· ≥ ·)) hp' hUge hprest
  rw [hUlen] at hrow
  have hUm : ∀ x ∈ shiftUp u (k + 1), m ≤ x := fun x hx => by
    have h2 := mem_shiftUp_lower u (k + 1) x hx; omega
  have hMm : ∀ x ∈ shiftUp v m, m ≤ x := fun x hx => mem_shiftUp_lower v m x hx
  have hSm : ∀ x ∈ SS.sort (· ≥ ·), x < m := fun x hx => by
    have h2 := hSsub ((Finset.mem_sort _).mp hx)
    simp only [Finset.mem_Icc] at h2
    omega
  have hcol := col_at p (shiftUp u (k + 1)) (shiftUp v m) (SS.sort (· ≥ ·)) hp' hUm hmk hMm hSm
  rw [hUlen, hMlen] at hcol
  have hL1 : s + d - 1 + 1 = s + d := by omega
  have hhook : partitionHookLength p (s + d - 1 + 1) m = ((s + d - 1 + 1 : ℕ) : ℤ) + h := by
    rw [partitionHookLength, hrow, hcol, hL1]
    omega
  have hpos : ∀ x ∈ rows k m (u, v, SS), 1 ≤ x := rows_pos hm hmk (u, v, SS) hSsub
  have hlen_le : (rows k m (u, v, SS)).length ≤ n := by
    have hsum := p.parts_sum
    rw [hp, Multiset.sum_coe] at hsum
    have hle := List.length_le_sum_of_one_le _ hpos
    omega
  have hlen_eq : (rows k m (u, v, SS)).length = (s + d - 1) + 1 + (s + SS.card) := by
    simp only [rows, List.length_append, List.length_cons, Finset.length_sort, hUlen, hMlen]
    ring
  have hr_le_n : s + d - 1 + 1 ≤ n := by omega
  have hnodup_list : (rows k m (u, v, SS)).Nodup := hsort.imp ne_of_gt
  have hnodup : p.parts.Nodup := by rw [hp]; exact Multiset.coe_nodup.mpr hnodup_list
  refine Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnodup⟩, s + d - 1 + 1,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hr_le_n⟩,
        ⟨by omega, hm, by rw [hrow]; exact hmk, hhook⟩, hrow⟩⟩

private theorem shape_subset_of_mem {n k m d : ℕ} {t : Shape} (ht : t ∈ shapes n k m d) :
    t.2.2.2 ⊆ Icc 1 (m - 1) := by
  obtain ⟨s, u, v, SS⟩ := t
  exact Finset.mem_powerset.mp (mem_shapes.mp ht).2.2.2

private theorem filter_mid_eq {k m s : ℕ} (hmk : m ≤ k) (hskm : s ≤ k - m)
    {u v : List ℕ} {S : Finset ℕ} (hvlen : v.length = s)
    (hvle : ∀ x ∈ v, x ≤ k - m - s) (hS : S ⊆ Icc 1 (m - 1)) :
    ((rows k m (u, v, S)).filter fun b => decide (m ≤ b ∧ b < k)) = shiftUp v m := by
  have hUex : ∀ x ∈ shiftUp u (k + 1), ¬ (m ≤ x ∧ x < k) := fun x hx h => by
    have h2 := mem_shiftUp_lower u (k + 1) x hx; omega
  have hMin : ∀ x ∈ shiftUp v m, m ≤ x ∧ x < k := fun x hx => by
    have hlo := mem_shiftUp_lower v m x hx
    obtain ⟨z, hz, hle⟩ := mem_shiftUp_upper v m x hx
    have hz2 := hvle z hz
    rw [hvlen] at hle
    have hlt : x < k := by omega
    exact ⟨hlo, hlt⟩
  have hSex : ∀ x ∈ S.sort (· ≥ ·), ¬ (m ≤ x ∧ x < k) := fun x hx h => by
    have h2 := hS ((Finset.mem_sort _).mp hx)
    simp only [Finset.mem_Icc] at h2
    omega
  have hUeq : ((shiftUp u (k + 1)).filter fun b => decide (m ≤ b ∧ b < k)) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx h => hUex x hx (of_decide_eq_true h)
  have hMeq : ((shiftUp v m).filter fun b => decide (m ≤ b ∧ b < k)) = shiftUp v m :=
    List.filter_eq_self.mpr fun x hx => decide_eq_true (hMin x hx)
  have hSeq : ((S.sort (· ≥ ·)).filter fun b => decide (m ≤ b ∧ b < k)) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx h => hSex x hx (of_decide_eq_true h)
  simp only [rows, List.filter_append, List.filter_cons, hUeq, hMeq, hSeq]
  simp

/-- Cut the sorted list at the qualifying row, removing the compulsory cells on each side. -/
private theorem exists_shape {n k m d : ℕ} {h : ℤ} (hm : 1 ≤ m) (hmk : m ≤ k)
    (hd : (d : ℤ) = k - m + 1 - h) (hh : h + m ≤ k) (p : n.Partition)
    (hp : p ∈ qualifying n m k h) :
    ∃ t ∈ shapes n k m d, p.parts = ↑(rows k m t.2) := by
  have hd1 : 1 ≤ d := by omega
  have hkm1 : 1 ≤ k := hm.trans hmk
  have hmem : p ∈ Nat.Partition.distincts n := (Finset.mem_filter.mp hp).1
  simp only [Nat.Partition.distincts] at hmem
  have hnodup : p.parts.Nodup := (Finset.mem_filter.mp hmem).2
  obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hp).2
  obtain ⟨hrn, hhook, hrk⟩ := Finset.mem_filter.mp hr
  obtain ⟨hr, -, -, he⟩ := hhook
  let l := p.parts.sort (· ≥ ·)
  have hl : (↑l : Multiset ℕ) = p.parts := Multiset.sort_eq ..
  have hpw_ge : l.Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
  have hnodup_l : l.Nodup := Multiset.coe_nodup.mp (by rw [hl]; exact hnodup)
  have hpw_gt : l.Pairwise (· > ·) :=
    (hpw_ge.and hnodup_l).imp fun ⟨a, b⟩ => lt_of_le_of_ne a (Ne.symm b)
  have hlen : r ≤ l.length := by
    by_contra! hlt
    have hcard : p.parts.card < r := by simpa [← hl] using hlt
    have emp : ((Icc 1 n).filter (fun j => r ≤ partitionColLen p j)) = ∅ :=
      filter_eq_empty_iff.mpr fun j _ hj =>
        hcard.not_ge (hj.trans (Multiset.card_le_card (Multiset.filter_le _ _)))
    rw [partitionRowLen, emp, card_empty] at hrk
    omega
  let i := r - 1
  have hi : i < l.length := by dsimp [i]; omega
  let u_seg := l.take i
  let v_seg := l.drop (i + 1)
  let a := l[i]
  have hl' : u_seg ++ a :: v_seg = l := by
    simpa only [u_seg, a, v_seg, List.getElem_cons_drop hi] using List.take_append_drop i l
  have hparts : p.parts = ↑(u_seg ++ a :: v_seg) := by rw [hl', hl]
  have hs : (u_seg ++ a :: v_seg).Pairwise (· ≥ ·) := hl' ▸ hpw_ge
  obtain ⟨hus, hvs, huv⟩ := List.pairwise_append.mp hs
  obtain ⟨hva, hvs⟩ := List.pairwise_cons.mp hvs
  have hua (x) (hx : x ∈ u_seg) : a ≤ x := huv x hx a List.mem_cons_self
  have hui : u_seg.length = i := List.length_take.trans (Nat.min_eq_left hi.le)
  have hur : u_seg.length + 1 = r := by dsimp [i] at hui; omega
  have ha := row_at p u_seg v_seg hparts hua hva
  rw [hur, hrk] at ha
  have hs_gt : (u_seg ++ a :: v_seg).Pairwise (· > ·) := hl' ▸ hpw_gt
  obtain ⟨hus_gt, hvs_cons, huv_gt⟩ := List.pairwise_append.mp hs_gt
  obtain ⟨hva_gt, hvs_gt⟩ := List.pairwise_cons.mp hvs_cons
  have hupper_gt : ∀ x ∈ u_seg, k < x := fun x hx => by
    have h2 := huv_gt x hx a List.mem_cons_self
    omega
  have hlower_lt : ∀ y ∈ v_seg, y < k := fun y hy => by
    have h2 := hva_gt y hy
    omega
  have hulen_rm1 : u_seg.length = r - 1 := by omega
  have htake_all : ∀ x ∈ u_seg ++ [a], m ≤ x := by
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · have h2 := hupper_gt x hx; omega
    · omega
  have ha_ge : m ≤ a := htake_all a (by simp)
  have eU : (u_seg.filter fun b => decide (m ≤ b)) = u_seg :=
    List.filter_eq_self.mpr fun b hb => decide_eq_true
      (htake_all b (List.mem_append.mpr (Or.inl hb)))
  set mid := v_seg.filter (fun b => decide (m ≤ b)) with hmiddef
  set sml := v_seg.filter (fun b => decide (¬ m ≤ b)) with hsmldef
  have hfilter_l : (l.filter fun b => decide (m ≤ b)) = u_seg ++ a :: mid := by
    rw [← hl', List.filter_append,
      List.filter_cons_of_pos (p := fun b => decide (m ≤ b)) (decide_eq_true ha_ge), eU,
      ← hmiddef]
  have hlen_filt : (l.filter fun b => decide (m ≤ b)).length = partitionColLen p m := by
    unfold partitionColLen
    rw [← hl, Multiset.filter_coe, Multiset.coe_card]
  have hr_le_t : r ≤ partitionColLen p m := by
    rw [← hlen_filt, hfilter_l]
    simp only [List.length_append, List.length_cons, hulen_rm1]
    omega
  have hmid_len : mid.length = partitionColLen p m - r := by
    have h1 : u_seg.length + 1 + mid.length = partitionColLen p m := by
      rw [← hlen_filt, hfilter_l, List.length_append, List.length_cons]
      omega
    rw [hulen_rm1] at h1
    omega
  have hr_eq : r = (partitionColLen p m - r) + d := by
    rw [partitionHookLength, hrk] at he
    omega
  have hu_len : u_seg.length = (partitionColLen p m - r) + d - 1 := by omega
  have hmid_pw : mid.Pairwise (· > ·) := by
    rw [hmiddef]
    exact List.Pairwise.filter _ hvs_gt
  have hmid_nodup : mid.Nodup := hmid_pw.imp ne_of_gt
  have hmid_mem_Icc : ∀ y ∈ mid, y ∈ Icc m (k - 1) := by
    intro y hy
    rw [hmiddef] at hy
    obtain ⟨hyv, hdec⟩ := List.mem_filter.mp hy
    have h1 : m ≤ y := of_decide_eq_true hdec
    have h2 : y < k := hlower_lt y hyv
    exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
  have hskm : partitionColLen p m - r ≤ k - m := by
    have hsub : mid.toFinset ⊆ Icc m (k - 1) := fun y hy => hmid_mem_Icc y
      (List.mem_toFinset.mp hy)
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hmid_nodup, Nat.card_Icc] at hcard
    rw [← hmid_len]
    omega
  have hu_pw := pairwise_unshiftUp u_seg (k + 1) hus_gt
  have hu_mem : ∀ z ∈ unshiftUp u_seg (k + 1), z ≤ n := by
    intro z hz
    obtain ⟨y, hy, hle⟩ := unshiftUp_mem_le u_seg (k + 1) z hz
    have hyn : y ≤ n := Nat.Partition.le_of_mem_parts (p := p) (by simp [hparts, hy])
    omega
  have hu : unshiftUp u_seg (k + 1) ∈ box ((partitionColLen p m - r) + d - 1) n := by
    refine (mem_box _ _ _).mpr ⟨?_, hu_pw, hu_mem⟩
    rw [length_unshiftUp]
    exact hu_len
  have hv_pw := pairwise_unshiftUp mid m hmid_pw
  have hv_mem : ∀ z ∈ unshiftUp mid m, z ≤ k - m - (partitionColLen p m - r) := by
    intro z hz
    by_cases hnil : mid = []
    · rw [hnil] at hz
      simp [unshiftUp] at hz
    · obtain ⟨y, w', hcons⟩ := List.exists_cons_of_ne_nil hnil
      rw [hcons] at hz hv_pw
      have hhead : z ≤ y - (m + w'.length) := pairwise_ge_all_le_head _ hv_pw z hz
      have hymid : y ∈ y :: w' := List.mem_cons_self
      have hyv : y ∈ v_seg := by
        have h1 : y ∈ v_seg.filter (fun b => decide (m ≤ b)) := by
          rw [← hmiddef, hcons]
          exact hymid
        exact (List.mem_filter.mp h1).1
      have hy_lt : y < k := hlower_lt y hyv
      have hlen_cons : w'.length + 1 = partitionColLen p m - r := by
        have h1 := hmid_len
        rw [hcons, List.length_cons] at h1
        exact h1
      omega
  have hv : unshiftUp mid m ∈ box (partitionColLen p m - r)
      (k - m - (partitionColLen p m - r)) := by
    refine (mem_box _ _ _).mpr ⟨?_, hv_pw, hv_mem⟩
    rw [length_unshiftUp]
    exact hmid_len
  have hsml_sub : sml.toFinset ⊆ Icc 1 (m - 1) := by
    intro y hy
    have hy2 := List.mem_toFinset.mp hy
    rw [hsmldef] at hy2
    obtain ⟨hyv, hdec⟩ := List.mem_filter.mp hy2
    have h1 : y < m := by
      have h0 := of_decide_eq_true hdec
      omega
    have h2 : 0 < y := p.parts_pos (by simp [hparts, hyv])
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hS : sml.toFinset ∈ (Icc 1 (m - 1)).powerset := Finset.mem_powerset.mpr hsml_sub
  have hUU : shiftUp (unshiftUp u_seg (k + 1)) (k + 1) = u_seg :=
    shiftUp_unshiftUp u_seg (k + 1) hus_gt
      (fun y hy => Nat.succ_le_of_lt (hupper_gt y hy))
  have hMM : shiftUp (unshiftUp mid m) m = mid :=
    shiftUp_unshiftUp mid m hmid_pw
      (fun y hy => (Finset.mem_Icc.mp (hmid_mem_Icc y hy)).1)
  have hSS : ((sml.toFinset.sort (· ≥ ·) : List ℕ) : Multiset ℕ) = ↑sml := by
    have hpair : sml.Pairwise (· ≥ ·) := by
      rw [hsmldef]
      exact List.Pairwise.filter _ hvs
    have hnod : sml.Nodup := by
      rw [hsmldef]
      exact List.Nodup.filter _ (hvs_gt.imp ne_of_gt)
    have hsort_eq := (List.toFinset_sort (· ≥ ·) hnod).mpr hpair
    rw [hsort_eq]
  have hsplit : ((v_seg : List ℕ) : Multiset ℕ) = ↑mid + ↑sml := by
    have h := Multiset.filter_add_not (fun b => m ≤ b) (↑v_seg : Multiset ℕ)
    simp only [Multiset.filter_coe] at h
    rw [← hmiddef, ← hsmldef] at h
    exact h.symm
  refine ⟨⟨partitionColLen p m - r, unshiftUp u_seg (k + 1), unshiftUp mid m,
    sml.toFinset⟩, mem_shapes.mpr ⟨hskm, hu, hv, hS⟩, ?_⟩
  rw [hparts]
  simp only [rows]
  rw [hUU, hMM, ha]
  rw [← Multiset.coe_add, ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.cons_coe,
    ← Multiset.coe_add, hsplit, hSS]

private theorem shapes_inj {n k m d : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k)
    {t t' : Shape} (ht : t ∈ shapes n k m d) (ht' : t' ∈ shapes n k m d)
    (he : (↑(rows k m t.2) : Multiset ℕ) = ↑(rows k m t'.2)) : t = t' := by
  obtain ⟨s, u, v, SS⟩ := t
  obtain ⟨s', u', v', SS'⟩ := t'
  obtain ⟨hskm, hu, hv, hSS⟩ := mem_shapes.mp ht
  obtain ⟨hskm', hu', hv', hSS'⟩ := mem_shapes.mp ht'
  obtain ⟨hulen, huge, -⟩ := (mem_box _ _ _).mp hu
  obtain ⟨hvlen, hvge, hvle⟩ := (mem_box _ _ _).mp hv
  obtain ⟨hulen', huge', -⟩ := (mem_box _ _ _).mp hu'
  obtain ⟨hvlen', hvge', hvle'⟩ := (mem_box _ _ _).mp hv'
  have hSsub := Finset.mem_powerset.mp hSS
  have hSsub' := Finset.mem_powerset.mp hSS'
  have hsort := rows_sorted hm hmk hskm huge hvge hvle hSsub hvlen
  have hsort' := rows_sorted hm hmk hskm' huge' hvge' hvle' hSsub' hvlen'
  have hl : rows k m (u, v, SS) = rows k m (u', v', SS') :=
    List.Perm.eq_of_pairwise' (hsort.imp le_of_lt) (hsort'.imp le_of_lt)
      (Multiset.coe_eq_coe.mp he)
  have hmid_eq : ((rows k m (u, v, SS)).filter fun b => decide (m ≤ b ∧ b < k)) =
      shiftUp v m :=
    filter_mid_eq hmk hskm hvlen hvle hSsub
  have hmid_eq' : ((rows k m (u', v', SS')).filter fun b => decide (m ≤ b ∧ b < k)) =
      shiftUp v' m :=
    filter_mid_eq hmk hskm' hvlen' hvle' hSsub'
  have es : s = s' := by
    have h1 := congrArg (List.filter fun b => decide (m ≤ b ∧ b < k)) hl
    rw [hmid_eq, hmid_eq'] at h1
    have h2 := congrArg List.length h1
    simp only [length_shiftUp, hvlen, hvlen'] at h2
    exact h2
  have hUlen : (shiftUp u (k + 1)).length = s + d - 1 := by rw [length_shiftUp, hulen]
  have hUlen' : (shiftUp u' (k + 1)).length = s' + d - 1 := by rw [length_shiftUp, hulen']
  have hMlen : (shiftUp v m).length = s := by rw [length_shiftUp, hvlen]
  have hMlen' : (shiftUp v' m).length = s' := by rw [length_shiftUp, hvlen']
  obtain ⟨hUeq, hrest⟩ := List.append_inj hl (by rw [hUlen, hUlen', es])
  have htail := (List.cons.inj hrest).2
  obtain ⟨hMeq, hSeq⟩ := List.append_inj htail (by rw [hMlen, hMlen', es])
  have hu_eq : u = u' := by
    have h1 := congrArg (unshiftUp · (k + 1)) hUeq
    rw [unshift_shiftUp, unshift_shiftUp] at h1
    exact h1
  have hv_eq : v = v' := by
    have h1 := congrArg (unshiftUp · m) hMeq
    rw [unshift_shiftUp, unshift_shiftUp] at h1
    exact h1
  have hS_eq : SS = SS' := by
    have h1 := congrArg List.toFinset hSeq
    rw [Finset.sort_toFinset, Finset.sort_toFinset] at h1
    exact h1
  cases hu_eq
  cases hv_eq
  cases hS_eq
  cases es
  rfl

private theorem count_shapes (n k m d : ℕ) (h : ℤ) (hm : 1 ≤ m) (hmk : m ≤ k)
    (hd : (d : ℤ) = k - m + 1 - h) (hh : h + m ≤ k) :
    ((qualifying n m k h).card : ℚ) =
      coeff n (∑ t ∈ shapes n k m d, (X : ℚ⟦X⟧) ^ (rows k m t.2).sum) := by
  let S := (shapes n k m d).filter (fun t => n = (rows k m t.2).sum)
  let assemble (t : Shape) (ht : t ∈ S) : n.Partition :=
    ⟨↑(rows k m t.2), fun hx => rows_pos hm hmk t.2
      (shape_subset_of_mem (Finset.mem_filter.mp ht).1) _ hx,
      (Multiset.sum_coe _).trans (Finset.mem_filter.mp ht).2.symm⟩
  have e : S.card = (qualifying n m k h).card := by
    apply card_bij assemble
    · rintro ⟨s, u, v, SS⟩ ht
      obtain ⟨hskm, hu, hv, hSS⟩ := mem_shapes.mp (Finset.mem_filter.mp ht).1
      exact qualifies_of_shape hm hmk hd hh hskm hu hv hSS _ rfl
    · intro t ht t' ht' e
      exact shapes_inj hm hmk (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht').1
        (congrArg Nat.Partition.parts e)
    · intro p hp
      obtain ⟨t, ht, he⟩ := exists_shape hm hmk hd hh p hp
      have hn := p.parts_sum
      rw [he, Multiset.sum_coe] at hn
      exact ⟨t, Finset.mem_filter.mpr ⟨ht, hn.symm⟩, Nat.Partition.ext he.symm⟩
  rw [← e, map_sum]
  simpa only [coeff_X_pow] using (sum_boole (R := ℚ)
    (fun t : Shape => n = (rows k m t.2).sum) (shapes n k m d)).symm

private theorem gaussBinom_symm {a b : ℕ} (h : b ≤ a) :
    gaussBinom (X : ℚ⟦X⟧) a (a - b) = gaussBinom X a b := by
  have e1 := gaussBinom_mul_qPochFin_mul_qPochFin (X : ℚ⟦X⟧) a (a - b) (by omega)
  have e2 := gaussBinom_mul_qPochFin_mul_qPochFin (X : ℚ⟦X⟧) a b h
  rw [Nat.sub_sub_self h] at e1
  have hc1 : PowerSeries.constantCoeff (qPochFin (X : ℚ⟦X⟧) (a - b)) = 1 := by
    simp [qPochFin, map_prod]
  have hc2 : PowerSeries.constantCoeff (qPochFin (X : ℚ⟦X⟧) b) = 1 := by
    simp [qPochFin, map_prod]
  have hu : IsUnit (qPochFin (X : ℚ⟦X⟧) (a - b) * qPochFin X b) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_mul, hc1, hc2, mul_one]
    exact isUnit_one
  exact IsUnit.mul_right_cancel hu (by linear_combination e1 - e2)

private theorem small_prod_eq (m : ℕ) (hm : 1 ≤ m) :
    ∏ i ∈ Icc 1 (m - 1), (1 + (X : ℚ⟦X⟧) ^ i) =
      ∏ i ∈ range (m - 1), (1 + X ^ (i + 1)) := by
  have hI : Icc 1 (m - 1) = Ico 1 m := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hI, Finset.prod_Ico_eq_prod_range]
  apply prod_congr rfl
  intro k _
  have hkk : 1 + k = k + 1 := Nat.add_comm 1 k
  rw [hkk]

end fixedColumnHook_part_distinct_genFun

open PowerSeries MathlibExt fixedColumnHook_part_distinct_genFun

/-- **Fixed column hooks from a part of size $k$ in distinct partitions.** Let $n$, $m \ge 1$
and $k \ge m$ be natural numbers and let $h$ be an integer with $h + m \le k$.
For a partition $\lambda$, write $\lambda_r$ for its $r$-th largest part ($0$ if it has fewer
than $r$ parts), $\lambda'_m$ for the number of its parts that are at least $m$, and
$h_{r,m}(\lambda) = \lambda_r + \lambda'_m - r - m + 1$ for the hook length of the square $(r, m)$.
The partition $\lambda$ has an $h$-fixed hook in column $m$ at row $r$ when $r \ge 1$,
$m \le \lambda_r$ and $h_{r,m}(\lambda) = r + h$.
The number of partitions $\lambda$ of $n$ into distinct parts that have an $h$-fixed hook in
column $m$ at some row $r \le n$ with $\lambda_r = k$ equals the coefficient of $q^n$ in
$$
\sum_{s=0}^{k-m} q^{s(k+m) + k(k-h-m+1) + \binom{s+k-m+1-h}{2} + \binom{s}{2}}
\frac{(-q;q)_{m-1}}{(q;q)_{s+k-h-m}} \binom{k-m}{s}_q,
$$
where $(q;q)_j = \prod_{i=1}^{j} (1 - q^i)$, $(-q;q)_j = \prod_{i=1}^{j} (1 + q^i)$ and
$\binom{a}{b}_q$ is the Gaussian binomial coefficient.

The denominator $(q;q)_{s+k-h-m}$ follows the journal version. The arXiv version
(arXiv:2406.08609) prints $(q;q)_{k-h-1}$, which is false: for $m = 1$, $k = 2$, $h = 0$ the
number of such partitions of $12$ is $3$, but the coefficient of $q^{12}$ is $2$.

Source: Philip Cuthbertson, *Fixed Hooks in Arbitrary Columns of Partitions*, INTEGERS 25
(2025), Article A28, Theorem 9 (`integers-2025-A28-thm-9`). -/
public theorem fixedColumnHook_part_distinct_genFun (n m k : ℕ) (h : ℤ) (hm : 1 ≤ m)
    (hmk : m ≤ k) (hh : h + m ≤ k) :
    (((Nat.Partition.distincts n).filter (fun p =>
        ((Finset.Icc 1 n).filter (fun s =>
          IsFixedColumnHook p m s h ∧ partitionRowLen p s = k)).Nonempty)).card : ℚ) =
      coeff n (∑ s ∈ Finset.range (k - m + 1),
        X ^ ((s : ℤ) * (k + m) + k * (k - h - m + 1) +
            (((s : ℤ) + k - m + 1 - h).toNat.choose 2 : ℕ) + (s.choose 2 : ℕ)).toNat *
          (∏ i ∈ Finset.range (m - 1), (1 + (X : ℚ⟦X⟧) ^ (i + 1))) *
          (qPochFin (X : ℚ⟦X⟧) ((s : ℤ) + k - h - m).toNat)⁻¹ * gaussBinom X (k - m) s)
    := by
  let d := ((k : ℤ) - m + 1 - h).toNat
  have hd : (d : ℤ) = k - m + 1 - h := Int.toNat_of_nonneg (by omega)
  have hd1 : 1 ≤ d := by omega
  change ((qualifying n m k h).card : ℚ) = _
  rw [count_shapes n k m d h hm hmk hd hh, weighted_shapes, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hskm : s ≤ k - m := Finset.mem_range_succ_iff.mp hs
  have hL1 : s + d - 1 + 1 = s + d := by omega
  set L : ℕ := s + d - 1 with hLdef
  have hL1z : (L : ℤ) + 1 = s + d := by exact_mod_cast hL1
  have hsd : ((s : ℤ) + k - m + 1 - h).toNat = L + 1 := by
    have h1 : (s : ℤ) + k - m + 1 - h = ((L + 1 : ℕ) : ℤ) := by
      push_cast
      linear_combination -hL1z - hd
    rw [h1, Int.toNat_natCast]
  have hE : ((L * (k + 1) + L.choose 2 + k + (s * m + s.choose 2) : ℕ) : ℤ) =
      (s : ℤ) * (k + m) + k * (k - h - m + 1) +
        ((((s : ℤ) + k - m + 1 - h).toNat.choose 2 : ℕ) : ℤ) + ((s.choose 2 : ℕ) : ℤ) := by
    rw [hsd, choose_two_succ]
    push_cast
    linear_combination k * hL1z + k * hd
  have hEt : L * (k + 1) + L.choose 2 + k + (s * m + s.choose 2) =
      ((s : ℤ) * (k + m) + k * (k - h - m + 1) +
        ((((s : ℤ) + k - m + 1 - h).toNat.choose 2 : ℕ) : ℤ) + ((s.choose 2 : ℕ) : ℤ)).toNat := by
    rw [← hE]
    exact (Int.toNat_natCast _).symm
  have hG : ((s : ℤ) + k - h - m).toNat = L := by
    have h1 : (s : ℤ) + k - h - m = (L : ℤ) := by linear_combination -hL1z - hd
    rw [h1, Int.toNat_natCast]
  have hG2M : s + (k - m - s) = k - m := by omega
  have hsym : gaussBinom (X : ℚ⟦X⟧) (k - m) (k - m - s) = gaussBinom X (k - m) s :=
    gaussBinom_symm hskm
  have hPE : ∏ i ∈ Finset.Icc 1 (m - 1), (1 + (X : ℚ⟦X⟧) ^ i) =
      ∏ i ∈ Finset.range (m - 1), (1 + X ^ (i + 1)) := small_prod_eq m hm
  rw [hG2M, hsym, hPE, hEt, hG]
  have hstab := coeff_box_stable L n
    (X ^ (((s : ℤ) * (k + m) + k * (k - h - m + 1) +
      ((((s : ℤ) + k - m + 1 - h).toNat.choose 2 : ℕ) : ℤ) + ((s.choose 2 : ℕ) : ℤ)).toNat) *
      gaussBinom X (k - m) s * ∏ i ∈ Finset.range (m - 1), (1 + X ^ (i + 1)))
  have eL : (X : ℚ⟦X⟧) ^ (((s : ℤ) * (k + m) + k * (k - h - m + 1) +
        ((((s : ℤ) + k - m + 1 - h).toNat.choose 2 : ℕ) : ℤ) + ((s.choose 2 : ℕ) : ℤ)).toNat) *
        gaussBinom (X : ℚ⟦X⟧) (L + n) n * gaussBinom (X : ℚ⟦X⟧) (k - m) s *
        ∏ i ∈ Finset.range (m - 1), (1 + (X : ℚ⟦X⟧) ^ (i + 1)) =
        ((X : ℚ⟦X⟧) ^ (((s : ℤ) * (k + m) + k * (k - h - m + 1) +
        ((((s : ℤ) + k - m + 1 - h).toNat.choose 2 : ℕ) : ℤ) + ((s.choose 2 : ℕ) : ℤ)).toNat) *
        gaussBinom (X : ℚ⟦X⟧) (k - m) s *
        ∏ i ∈ Finset.range (m - 1), (1 + (X : ℚ⟦X⟧) ^ (i + 1))) *
        gaussBinom (X : ℚ⟦X⟧) (L + n) n := by ring
  have eR : (X : ℚ⟦X⟧) ^ (((s : ℤ) * (k + m) + k * (k - h - m + 1) +
        ((((s : ℤ) + k - m + 1 - h).toNat.choose 2 : ℕ) : ℤ) + ((s.choose 2 : ℕ) : ℤ)).toNat) *
        (∏ i ∈ Finset.range (m - 1), (1 + (X : ℚ⟦X⟧) ^ (i + 1))) *
        (qPochFin (X : ℚ⟦X⟧) L)⁻¹ * gaussBinom (X : ℚ⟦X⟧) (k - m) s =
        ((X : ℚ⟦X⟧) ^ (((s : ℤ) * (k + m) + k * (k - h - m + 1) +
        ((((s : ℤ) + k - m + 1 - h).toNat.choose 2 : ℕ) : ℤ) + ((s.choose 2 : ℕ) : ℤ)).toNat) *
        gaussBinom (X : ℚ⟦X⟧) (k - m) s *
        ∏ i ∈ Finset.range (m - 1), (1 + (X : ℚ⟦X⟧) ^ (i + 1))) *
        (qPochFin (X : ℚ⟦X⟧) L)⁻¹ := by ring
  rw [eL, eR]
  exact hstab

end MetaMathlibExt
