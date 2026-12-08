/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AP.Basic
public import MathlibExt.Combinatorics.Additive.BoundedSubsetSums
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Additive.YangChen

/-!
# Yang–Chen inverse theorem for four terms

For four strictly increasing integers, positive capacities `r` and
`2 ≤ h ≤ r 0 + r 1 + r 2 + r 3 - 2`, the generalized `h`-fold sumset attains the Yang–Chen
bound exactly when the outer gaps agree if `r 1 = r 2 = 1`, and exactly for arithmetic
progressions of length four if `r 1 ≥ 2` or `r 2 ≥ 2`.

## References

* Quan-Hui Yang and Yong-Gao Chen, *On the cardinality of general h-fold sumsets*,
  European Journal of Combinatorics 47 (2015), pp. 103–114
  (the four-term inverse theorem).
* Raj Kumar Mistri, *Subset and Subsequence Sums with Bounded Numbers of Terms*,
  INTEGERS 24 (2024), Article A116, Theorem 5 (Yang and Chen).
-/

namespace MetaMathlibExt

namespace YangChenFour

private def Feasible {k : ℕ} (r : Fin k → ℕ) (h : ℕ) (s : Fin k → ℕ) : Prop :=
  (∀ i, s i ≤ r i) ∧ ∑ i, s i = h

private def weight {k : ℕ} (a : Fin k → ℤ) (s : Fin k → ℕ) : ℤ := ∑ i, a i * s i

private abbrev idx {k : ℕ} (i : Fin k) : ℤ := i.val

private lemma mem_sumset {k : ℕ} {a : Fin k → ℤ} {r : Fin k → ℕ} {h : ℕ} {x : ℤ} :
    x ∈ generalizedHFoldSumset a r h ↔ ∃ s, Feasible r h s ∧ weight a s = x := by
  rw [generalizedHFoldSumset_eq_image_coefficients]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, nsmul_eq_mul]
  constructor
  · rintro ⟨s, hsum, hx⟩
    refine ⟨fun i => (s i).val, ⟨fun i => Nat.le_of_lt_succ (s i).isLt, hsum⟩, ?_⟩
    simpa only [weight, mul_comm] using hx
  · rintro ⟨s, hs, hx⟩
    refine ⟨fun i => ⟨s i, Nat.lt_succ_of_le (hs.1 i)⟩, hs.2, ?_⟩
    simpa only [weight, mul_comm] using hx

-- Centering at the cutoff makes the contribution of each coordinate minimal.
private lemma weight_le_of_packed {k : ℕ} {r s t : Fin k → ℕ} {h : ℕ} {a : Fin k → ℤ}
    (c : ℤ) (hs : Feasible r h s) (ht : Feasible r h t)
    (hfull : ∀ i, a i < c → s i = r i) (hempty : ∀ i, c < a i → s i = 0) :
    weight a s ≤ weight a t := by
  have centered (v : Fin k → ℕ) (hv : Feasible r h v) :
      ∑ i, (a i - c) * v i = weight a v - c * h := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, weight]
    rw [← Nat.cast_sum, hv.2]
  have hle : ∑ i, (a i - c) * s i ≤ ∑ i, (a i - c) * t i := by
    apply Finset.sum_le_sum
    intro i _
    rcases lt_trichotomy (a i) c with hi | hi | hi
    · rw [hfull i hi]
      exact mul_le_mul_of_nonpos_left (by exact_mod_cast ht.1 i) (by omega)
    · simp [hi]
    · rw [hempty i hi]
      simp only [Nat.cast_zero, mul_zero]
      exact mul_nonneg (by omega) (Int.natCast_nonneg _)
  rwa [centered s hs, centered t ht, sub_le_sub_iff_right] at hle

private def capacity {k : ℕ} (e : Equiv.Perm (Fin k)) (r : Fin k → ℕ) (n : ℕ) : ℕ :=
  ∑ i : Fin k with (e i).val < n, r i

private def cutoff {k : ℕ} (e : Equiv.Perm (Fin k)) (r : Fin k → ℕ) (h : ℕ) : ℕ :=
  Nat.findGreatest (fun n => capacity e r n ≤ h) k

-- Fill the coordinates in the order prescribed by e, with at most one partial coordinate.
private lemma exists_packed {k : ℕ} (e : Equiv.Perm (Fin k)) (r : Fin k → ℕ) (h : ℕ)
    (hhr : h ≤ ∑ i, r i) (a : Fin k → ℤ) (b : ℤ) (ha : ∀ i, a i = idx (e i) + b) :
    let m := cutoff e r h
    ∃ s, Feasible r h s ∧
      weight a s = (∑ i : Fin k with (e i).val < m, a i * r i) +
        ((h : ℤ) - capacity e r m) * (m + b) ∧
      ∀ t, Feasible r h t → weight a s ≤ weight a t := by
  dsimp only
  let m := cutoff e r h
  have hmk : m ≤ k := Nat.findGreatest_le _
  have hpre : capacity e r m ≤ h :=
    Nat.findGreatest_spec (P := fun n => capacity e r n ≤ h) (Nat.zero_le k)
      (by simp [capacity])
  by_cases hm : m = k
  · have hall (i : Fin k) : (e i).val < m := by simpa only [hm] using (e i).isLt
    have hcap : capacity e r m = ∑ i, r i := by simp [capacity, hall]
    have htot : ∑ i, r i = h := by omega
    have hf : Feasible r h r := ⟨fun _ => le_rfl, htot⟩
    refine ⟨r, hf, ?_, fun t ht => weight_le_of_packed ((m : ℤ) + b) hf ht
      (fun _ _ => rfl) (fun i hi => ?_)⟩
    · change weight a r = (∑ i : Fin k with (e i).val < m, _) + ((h : ℤ) - capacity e r m) * _
      simp [weight, hall, hcap.trans htot]
    · have := hall i
      rw [ha] at hi
      unfold idx at hi
      omega
  · let j := e.symm ⟨m, by omega⟩
    have hj : (e j).val = m := by simp [j]
    have heq (i : Fin k) : (e i).val = m ↔ i = j := by
      rw [← hj, Fin.val_inj, e.injective.eq_iff]
    let base := fun i => if (e i).val < m then r i else 0
    have hbase : ∑ i, base i = capacity e r m := by simp [base, capacity, Finset.sum_filter]
    have hnext : capacity e r (m + 1) = capacity e r m + r j := by
      have split_at (i : Fin k) : (if (e i).val < m + 1 then r i else 0) =
          base i + (if i = j then r i else 0) := by
        by_cases hij : i = j
        · subst i
          simp [hj, base]
        · have := (heq i).not.mpr hij
          simp [base, hij, show (e i).val < m + 1 ↔ (e i).val < m by omega]
      simp only [capacity, Finset.sum_filter, split_at, Finset.sum_add_distrib]
      simp [base]
    have hmax : ¬ capacity e r (m + 1) ≤ h :=
      Nat.findGreatest_is_greatest (P := fun n => capacity e r n ≤ h)
        (show m < m + 1 by omega) (by omega)
    let d := h - capacity e r m
    let s := fun i => base i + if i = j then d else 0
    have hs : Feasible r h s := by
      constructor
      · intro i
        by_cases hij : i = j
        · subst i
          simp [s, base, hj, d]
          omega
        · simp [s, base, hij]
          split <;> omega
      · simp [s, Finset.sum_add_distrib, hbase, d, hpre]
    refine ⟨s, hs, ?_, fun t ht => weight_le_of_packed ((m : ℤ) + b) hs ht ?_ ?_⟩
    · change weight a s = (∑ i : Fin k with (e i).val < m, _) + _
      have haj : a j = (m : ℤ) + b := by simp [ha, idx, hj]
      simp [weight, s, base, Finset.sum_filter, mul_add, mul_ite, Finset.sum_add_distrib,
        apply_ite Nat.cast, d, Nat.cast_sub hpre, haj, mul_comm, m]
    · intro i hi
      rw [ha] at hi
      have hlt : (e i).val < m := by simpa [idx] using hi
      have hij := (heq i).not.mp hlt.ne
      simp [s, base, hlt, hij]
    · intro i hi
      rw [ha] at hi
      have hgt : m < (e i).val := by simpa [idx] using hi
      have hij := (heq i).not.mp hgt.ne'
      simp [s, base, hgt.not_gt, hij]

private lemma weight_neg {k : ℕ} (a : Fin k → ℤ) (s : Fin k → ℕ) :
    weight (-a) s = -weight a s := by simp [weight]

-- Unless the rightmost packing has been reached, one occupied coordinate has room to its right.
private lemma exists_adjacent {k : ℕ} {r s t : Fin k → ℕ} {h : ℕ} (hr : ∀ i, 0 < r i)
    (hh : 0 < h) (hs : Feasible r h s) (ht : Feasible r h t)
    (hlt : weight idx s < weight idx t) :
    ∃ i j : Fin k, j.val = i.val + 1 ∧ 0 < s i ∧ s j < r j := by
  by_contra! hstop
  let occupied := Finset.univ.filter fun i => 0 < s i
  have hne : occupied.Nonempty :=
    Finset.filter_nonempty_iff.mpr (Finset.sum_pos_iff.mp (hs.2.symm ▸ hh))
  let m := occupied.min' hne
  have hmpos : 0 < s m := (Finset.mem_filter.mp (occupied.min'_mem hne)).2
  have hright (n : ℕ) (hn : m.val ≤ n) (hnk : n < k) :
      0 < s ⟨n, hnk⟩ ∧ (m.val < n → s ⟨n, hnk⟩ = r ⟨n, hnk⟩) := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨hmpos, fun hlt => (lt_irrefl _ hlt).elim⟩
    | succ n hn ih =>
      let i : Fin k := ⟨n, by omega⟩
      let j : Fin k := ⟨n + 1, hnk⟩
      have hfull : s j = r j := le_antisymm (hs.1 j) (hstop i j rfl (ih i.isLt).1)
      exact ⟨hfull ▸ hr j, fun _ => hfull⟩
  have hle := weight_le_of_packed (a := -idx) (-idx m) hs ht (by
    intro i hi
    exact (hright i.val (by simpa [idx] using hi.le) i.isLt).2 (by simpa [idx] using hi)) (by
    intro i hi
    by_contra! hn
    have hmi : m ≤ i := occupied.min'_le i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hn⟩)
    have : i < m := by simpa [idx] using hi
    omega)
  rw [weight_neg, weight_neg] at hle
  omega

private lemma move_one {k : ℕ} {r s : Fin k → ℕ} {h : ℕ} (hs : Feasible r h s)
    {i j : Fin k} (hij : i ≠ j) (hi : 0 < s i) (hj : s j < r j) :
    ∃ u, Feasible r h u ∧ ∀ a, weight a u + a i = weight a s + a j := by
  let u := fun l => (s l - if l = i then 1 else 0) + if l = j then 1 else 0
  have balance (l : Fin k) :
      u l + (if l = i then 1 else 0) = s l + (if l = j then 1 else 0) := by
    by_cases hli : l = i
    · subst l
      simp [u, hij]
      omega
    · simp [u, hli]
  refine ⟨u, ⟨?_, ?_⟩, ?_⟩
  · intro l
    by_cases hlj : l = j
    · subst l
      simpa [u, Ne.symm hij] using Nat.succ_le_of_lt hj
    · simpa [u, hlj] using (Nat.sub_le (s l) (if l = i then 1 else 0)).trans (hs.1 l)
  · have heq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun l _ => balance l)
    simpa [Finset.sum_add_distrib, hs.2] using heq
  · intro a
    have heq (l : Fin k) := congrArg (fun n : ℕ => a l * (n : ℤ)) (balance l)
    have := Finset.sum_congr (s₁ := Finset.univ) rfl (fun l _ => heq l)
    simpa [weight, Nat.cast_add, mul_add, mul_ite, apply_ite Nat.cast, Finset.sum_add_distrib]
      using this

private lemma count_steps {k : ℕ} {r t : Fin k → ℕ} {h : ℕ} {a : Fin k → ℤ}
    (hr : ∀ i, 0 < r i) (hh : 0 < h) (ha : StrictMono a) (ht : Feasible r h t)
    (n : ℕ) (s : Fin k → ℕ) (hs : Feasible r h s) (hn : weight idx s + n ≤ weight idx t) :
    n + 1 ≤ ((generalizedHFoldSumset a r h).filter fun x => weight a s ≤ x).card := by
  have mem (v : Fin k → ℕ) (hv : Feasible r h v) : weight a v ∈ generalizedHFoldSumset a r h :=
    mem_sumset.mpr ⟨v, hv, rfl⟩
  induction n generalizing s with
  | zero => exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨mem s hs, le_rfl⟩⟩
  | succ n ih =>
    obtain ⟨i, j, hij, hi, hj⟩ := exists_adjacent hr hh hs ht (by omega)
    have hlt : i < j := Fin.mk_lt_mk.mpr (by omega)
    obtain ⟨u, hu, hmove⟩ := move_one hs hlt.ne hi hj
    have hidx := hmove idx
    change weight idx u + (i.val : ℤ) = weight idx s + (j.val : ℤ) at hidx
    have hinc : weight a s < weight a u := by
      have := hmove a
      have := ha hlt
      omega
    have hcount := ih u hu (by omega)
    refine hcount.trans_lt (Finset.card_lt_card ?_)
    apply (Finset.ssubset_iff_of_subset (Finset.monotone_filter_right _ fun _ _ hx =>
      hinc.le.trans hx)).mpr
    exact ⟨weight a s, Finset.mem_filter.mpr ⟨mem s hs, le_rfl⟩,
      fun hx => hinc.not_ge (Finset.mem_filter.mp hx).2⟩

-- Complementing a coefficient tuple reverses the weight order.
private lemma feasible_compl {k : ℕ} {r s : Fin k → ℕ} {h : ℕ} (hs : Feasible r h s) :
    Feasible r ((∑ i, r i) - h) (r - s) :=
  ⟨fun i => Nat.sub_le .., by
    change ∑ i, (r i - s i) = _
    rw [Finset.sum_tsub_distrib _ (fun i _ => hs.1 i), hs.2]⟩

private lemma weight_compl {k : ℕ} {r s : Fin k → ℕ} {h : ℕ} (hs : Feasible r h s)
    (a : Fin k → ℤ) :
    weight a (r - s) = weight a r - weight a s := by
  simp only [weight, Pi.sub_apply, Nat.cast_sub (hs.1 _), mul_sub, Finset.sum_sub_distrib]

private lemma count_steps_below {k : ℕ} {r s t : Fin k → ℕ} {h : ℕ} {a : Fin k → ℤ}
    (hr : ∀ i, 0 < r i) (hh : h < ∑ i, r i) (ha : StrictMono a)
    (hs : Feasible r h s) (ht : Feasible r h t)
    (n : ℕ) (hn : weight idx t + n ≤ weight idx s) :
    n + 1 ≤ ((generalizedHFoldSumset a r h).filter fun x => x ≤ weight a s).card := by
  let h' := (∑ i, r i) - h
  have hsteps := count_steps hr (show 0 < h' by dsimp [h']; omega) ha (feasible_compl ht)
    n (r - s) (feasible_compl hs) (by
      rw [weight_compl ht, weight_compl hs]
      omega)
  refine hsteps.trans (Finset.card_le_card_of_injOn (fun x => weight a r - x) ?_
    sub_right_injective.injOn)
  intro x hx
  obtain ⟨hx, hxorder⟩ := Finset.mem_filter.mp hx
  obtain ⟨u, hu, rfl⟩ := mem_sumset.mp hx
  have htotal : (∑ i, r i) - h' = h := by dsimp [h']; omega
  rw [weight_compl hs] at hxorder
  exact Finset.mem_filter.mpr ⟨mem_sumset.mpr ⟨r - u, htotal ▸ feasible_compl hu,
    weight_compl hu a⟩, by change weight a r - weight a u ≤ weight a s; omega⟩

private lemma feasible_four_iff {r s : Fin 4 → ℕ} {h : ℕ} :
    Feasible r h s ↔ (∀ i, s i ≤ r i) ∧ s 0 + s 1 + s 2 + s 3 = h := by
  rw [Feasible, Fin.sum_univ_four]

private lemma weight_four (a : Fin 4 → ℤ) (s : Fin 4 → ℕ) :
    weight a s = a 0 * s 0 + a 1 * s 1 + a 2 * s 2 + a 3 * s 3 := by
  simp only [weight, Fin.sum_univ_four]

private lemma weight_four_centered {a : Fin 4 → ℤ} {r s : Fin 4 → ℕ} {h : ℕ}
    (hs : Feasible r h s) :
    weight a s = a 0 * h + (a 1 - a 0) * s 1 +
      (a 2 - a 0) * s 2 + (a 3 - a 0) * s 3 := by
  have hsum : (s 0 : ℤ) + s 1 + s 2 + s 3 = h := by exact_mod_cast (feasible_four_iff.mp hs).2
  rw [weight_four, ← hsum]
  ring

-- Two legal single moves with a common endpoint force the sumset past the bound.
private lemma card_gt_of_diamond {a : Fin 4 → ℤ} (ha : StrictMono a)
    {r : Fin 4 → ℕ} (hr : ∀ i, 0 < r i) {h : ℕ} (hh : 2 ≤ h)
    (htotal : h < ∑ i, r i)
    {s x y u : Fin 4 → ℕ} (hs : Feasible r h s) (hx : Feasible r h x)
    (hy : Feasible r h y) (hu : Feasible r h u)
    (hxs : weight a s < weight a x) (hxu : weight a x < weight a u)
    (hys : weight a s < weight a y) (hyu : weight a y < weight a u)
    (hxy : weight a x ≠ weight a y)
    (hidx : weight idx u = weight idx s + 2) :
    (generalizedHFoldSumset idx r h).card < (generalizedHFoldSumset a r h).card := by
  obtain ⟨lo, hlo, _, hmin⟩ := exists_packed (Equiv.refl _) r h htotal.le idx 0 (by simp)
  obtain ⟨hi, hhi, _, hmax⟩ := exists_packed Fin.revPerm r h htotal.le (-idx) (1 - 4) (by
    intro i
    simp only [Pi.neg_apply, idx, Fin.revPerm_apply, Fin.val_rev]
    omega)
  simp only [weight_neg, neg_le_neg_iff] at hmax
  have hsrank := hmin s hs
  have hurank := hmax u hu
  let n := (weight idx s - weight idx lo).toNat
  let m := (weight idx hi - weight idx u).toNat
  have hL := count_steps_below hr htotal ha hs hlo n (by dsimp [n]; omega)
  have hU := count_steps hr (by omega) ha hhi m u hu (by dsimp [m]; omega)
  let S := generalizedHFoldSumset a r h
  let L := S.filter fun v => v ≤ weight a s
  let U := S.filter fun v => weight a u ≤ v
  have hdis : Disjoint L U := by
    refine Finset.disjoint_left.mpr fun z hz hz' => ?_
    have hzL := (Finset.mem_filter.mp hz).2
    have hzU := (Finset.mem_filter.mp hz').2
    omega
  have hmiddle (z : ℤ) (hz1 : weight a s < z) (hz2 : z < weight a u) : z ∉ L ∪ U := by
    intro hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact hz1.not_ge (Finset.mem_filter.mp hz).2
    · exact hz2.not_ge (Finset.mem_filter.mp hz).2
  have hX := hmiddle (weight a x) hxs hxu
  have hY := hmiddle (weight a y) hys hyu
  have hsub : insert (weight a x) (insert (weight a y) (L ∪ U)) ⊆ S := by
    refine Finset.insert_subset_iff.mpr ⟨mem_sumset.mpr ⟨x, hx, rfl⟩, ?_⟩
    exact Finset.insert_subset_iff.mpr ⟨mem_sumset.mpr ⟨y, hy, rfl⟩,
      Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..)⟩
  have hcount := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simpa [hxy] using hX),
    Finset.card_insert_of_notMem hY, Finset.card_union_of_disjoint hdis] at hcount
  have hidx : generalizedHFoldSumset idx r h ⊆ Finset.Icc (weight idx lo) (weight idx hi) := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := mem_sumset.mp hz
    exact Finset.mem_Icc.mpr ⟨hmin v hv, hmax v hv⟩
  have hidxCount := Finset.card_le_card hidx
  rw [Int.card_Icc] at hidxCount
  change n + 1 ≤ L.card at hL
  change m + 1 ≤ U.card at hU
  dsimp only [n, m] at hL hU
  change _ < S.card
  omega

-- Distinct outer gaps force the sumset past the consecutive-tuple count.
private lemma card_gt_of_outer_gaps_ne {a : Fin 4 → ℤ} (ha : StrictMono a)
    {r : Fin 4 → ℕ} (hr : ∀ i, 0 < r i) {h : ℕ} (hh : 2 ≤ h)
    (hhr : h + 2 ≤ r 0 + r 1 + r 2 + r 3)
    (hgap : a 1 - a 0 ≠ a 3 - a 2) :
    (generalizedHFoldSumset idx r h).card < (generalizedHFoldSumset a r h).card := by
  have hr0 := hr 0
  have hr1 := hr 1
  have hr2 := hr 2
  have hr3 := hr 3
  have htotal : h < ∑ i, r i := by rw [Fin.sum_univ_four]; omega
  let r' : Fin 4 → ℕ := ![r 0 - 1, r 1 - 1, r 2 - 1, r 3 - 1]
  have hcap : h - 2 ≤ ∑ i, r' i := by
    simp [Fin.sum_univ_four, r']
    omega
  obtain ⟨t, ht, _, _⟩ := exists_packed (Equiv.refl _) r' (h - 2) hcap idx 0 (by simp)
  let s : Fin 4 → ℕ := ![t 0 + 1, t 1, t 2 + 1, t 3]
  have ht0 : t 0 ≤ r 0 - 1 := ht.1 0
  have ht1 : t 1 ≤ r 1 - 1 := ht.1 1
  have ht2 : t 2 ≤ r 2 - 1 := ht.1 2
  have ht3 : t 3 ≤ r 3 - 1 := ht.1 3
  have hs : Feasible r h s := by
    refine feasible_four_iff.mpr ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [s] <;> omega
    · have hsum := (feasible_four_iff.mp ht).2
      simp [s]
      omega
  obtain ⟨x, hx, hmoveX⟩ := move_one hs (show (0 : Fin 4) ≠ 1 by decide)
    (show 0 < s 0 by simp [s]) (show s 1 < r 1 by simp [s]; omega)
  obtain ⟨y, hy, hmoveY⟩ := move_one hs (show (2 : Fin 4) ≠ 3 by decide)
    (show 0 < s 2 by simp [s]) (show s 3 < r 3 by simp [s]; omega)
  let u : Fin 4 → ℕ := ![s 0 - 1, s 1 + 1, s 2 - 1, s 3 + 1]
  have hs0 : 1 ≤ s 0 := by simp [s]
  have hs2 : 1 ≤ s 2 := by simp [s]
  have hu : Feasible r h u := by
    refine feasible_four_iff.mpr ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [u, s] <;> omega
    · have hsum := (feasible_four_iff.mp hs).2
      simp [u]
      omega
  have hwx : weight a x = weight a s + (a 1 - a 0) := by
    have := hmoveX a
    omega
  have hwy : weight a y = weight a s + (a 3 - a 2) := by
    have := hmoveY a
    omega
  have hu0 : u 0 = s 0 - 1 := rfl
  have hu1 : u 1 = s 1 + 1 := rfl
  have hu2 : u 2 = s 2 - 1 := rfl
  have hu3 : u 3 = s 3 + 1 := rfl
  have hwu : weight a u = weight a s + (a 1 - a 0) + (a 3 - a 2) := by
    rw [weight_four, weight_four, hu0, hu1, hu2, hu3]
    simp only [Nat.cast_sub hs0, Nat.cast_sub hs2, Nat.cast_add, Nat.cast_one]
    ring
  have h01 : a 0 < a 1 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have hidx : weight idx u = weight idx s + 2 := by
    have hi0 : idx (0 : Fin 4) = 0 := rfl
    have hi1 : idx (1 : Fin 4) = 1 := rfl
    have hi2 : idx (2 : Fin 4) = 2 := rfl
    have hi3 : idx (3 : Fin 4) = 3 := rfl
    rw [weight_four, weight_four, hi0, hi1, hi2, hi3, hu0, hu1, hu2, hu3]
    simp only [Nat.cast_sub hs0, Nat.cast_sub hs2, Nat.cast_add, Nat.cast_one]
    ring
  refine card_gt_of_diamond ha hr hh htotal hs hx hy hu ?_ ?_ ?_ ?_ ?_ hidx <;>
    omega

-- With a repeated middle entry on the left, distinct left gaps force past the bound.
private lemma card_gt_of_left_gaps_ne {a : Fin 4 → ℤ} (ha : StrictMono a)
    {r : Fin 4 → ℕ} (hr : ∀ i, 0 < r i) {h : ℕ} (hh : 2 ≤ h)
    (hhr : h + 2 ≤ r 0 + r 1 + r 2 + r 3) (hr1 : 2 ≤ r 1)
    (hgap : a 1 - a 0 ≠ a 2 - a 1) :
    (generalizedHFoldSumset idx r h).card < (generalizedHFoldSumset a r h).card := by
  have hr0 := hr 0
  have hr2 := hr 2
  have hr3 := hr 3
  have htotal : h < ∑ i, r i := by rw [Fin.sum_univ_four]; omega
  let r' : Fin 4 → ℕ := ![r 0 - 1, r 1 - 2, r 2 - 1, r 3]
  have hcap : h - 2 ≤ ∑ i, r' i := by
    simp [Fin.sum_univ_four, r']
    omega
  obtain ⟨t, ht, _, _⟩ := exists_packed (Equiv.refl _) r' (h - 2) hcap idx 0 (by simp)
  let s : Fin 4 → ℕ := ![t 0 + 1, t 1 + 1, t 2, t 3]
  have ht0 : t 0 ≤ r 0 - 1 := ht.1 0
  have ht1 : t 1 ≤ r 1 - 2 := ht.1 1
  have ht2 : t 2 ≤ r 2 - 1 := ht.1 2
  have ht3 : t 3 ≤ r 3 := ht.1 3
  have hs : Feasible r h s := by
    refine feasible_four_iff.mpr ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [s] <;> omega
    · have hsum := (feasible_four_iff.mp ht).2
      simp [s]
      omega
  obtain ⟨x, hx, hmoveX⟩ := move_one hs (show (0 : Fin 4) ≠ 1 by decide)
    (show 0 < s 0 by simp [s]) (show s 1 < r 1 by simp [s]; omega)
  obtain ⟨y, hy, hmoveY⟩ := move_one hs (show (1 : Fin 4) ≠ 2 by decide)
    (show 0 < s 1 by simp [s]) (show s 2 < r 2 by simp [s]; omega)
  let u : Fin 4 → ℕ := ![s 0 - 1, s 1, s 2 + 1, s 3]
  have hs0 : 1 ≤ s 0 := by simp [s]
  have hu : Feasible r h u := by
    refine feasible_four_iff.mpr ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [u, s] <;> omega
    · have hsum := (feasible_four_iff.mp hs).2
      simp [u]
      omega
  have hwx : weight a x = weight a s + (a 1 - a 0) := by
    have := hmoveX a
    omega
  have hwy : weight a y = weight a s + (a 2 - a 1) := by
    have := hmoveY a
    omega
  have hu0 : u 0 = s 0 - 1 := rfl
  have hu1 : u 1 = s 1 := rfl
  have hu2 : u 2 = s 2 + 1 := rfl
  have hu3 : u 3 = s 3 := rfl
  have hwu : weight a u = weight a s + (a 1 - a 0) + (a 2 - a 1) := by
    rw [weight_four, weight_four, hu0, hu1, hu2, hu3, Nat.cast_sub hs0, Nat.cast_add,
      Nat.cast_one]
    ring
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have hidx : weight idx u = weight idx s + 2 := by
    have hi0 : idx (0 : Fin 4) = 0 := rfl
    have hi1 : idx (1 : Fin 4) = 1 := rfl
    have hi2 : idx (2 : Fin 4) = 2 := rfl
    have hi3 : idx (3 : Fin 4) = 3 := rfl
    rw [weight_four, weight_four, hi0, hi1, hi2, hi3, hu0, hu1, hu2, hu3, Nat.cast_sub hs0,
      Nat.cast_add, Nat.cast_one]
    ring
  refine card_gt_of_diamond ha hr hh htotal hs hx hy hu ?_ ?_ ?_ ?_ ?_ hidx <;>
    omega

-- With a repeated middle entry on the right, distinct right gaps force past the bound.
private lemma card_gt_of_right_gaps_ne {a : Fin 4 → ℤ} (ha : StrictMono a)
    {r : Fin 4 → ℕ} (hr : ∀ i, 0 < r i) {h : ℕ} (hh : 2 ≤ h)
    (hhr : h + 2 ≤ r 0 + r 1 + r 2 + r 3) (hr2 : 2 ≤ r 2)
    (hgap : a 2 - a 1 ≠ a 3 - a 2) :
    (generalizedHFoldSumset idx r h).card < (generalizedHFoldSumset a r h).card := by
  have hr0 := hr 0
  have hr1 := hr 1
  have hr3 := hr 3
  have htotal : h < ∑ i, r i := by rw [Fin.sum_univ_four]; omega
  let r' : Fin 4 → ℕ := ![r 0, r 1 - 1, r 2 - 2, r 3 - 1]
  have hcap : h - 2 ≤ ∑ i, r' i := by
    simp [Fin.sum_univ_four, r']
    omega
  obtain ⟨t, ht, _, _⟩ := exists_packed (Equiv.refl _) r' (h - 2) hcap idx 0 (by simp)
  let s : Fin 4 → ℕ := ![t 0, t 1 + 1, t 2 + 1, t 3]
  have ht0 : t 0 ≤ r 0 := ht.1 0
  have ht1 : t 1 ≤ r 1 - 1 := ht.1 1
  have ht2 : t 2 ≤ r 2 - 2 := ht.1 2
  have ht3 : t 3 ≤ r 3 - 1 := ht.1 3
  have hs : Feasible r h s := by
    refine feasible_four_iff.mpr ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [s] <;> omega
    · have hsum := (feasible_four_iff.mp ht).2
      simp [s]
      omega
  obtain ⟨x, hx, hmoveX⟩ := move_one hs (show (1 : Fin 4) ≠ 2 by decide)
    (show 0 < s 1 by simp [s]) (show s 2 < r 2 by simp [s]; omega)
  obtain ⟨y, hy, hmoveY⟩ := move_one hs (show (2 : Fin 4) ≠ 3 by decide)
    (show 0 < s 2 by simp [s]) (show s 3 < r 3 by simp [s]; omega)
  let u : Fin 4 → ℕ := ![s 0, s 1 - 1, s 2, s 3 + 1]
  have hs1 : 1 ≤ s 1 := by simp [s]
  have hu : Feasible r h u := by
    refine feasible_four_iff.mpr ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [u, s] <;> omega
    · have hsum := (feasible_four_iff.mp hs).2
      simp [u]
      omega
  have hwx : weight a x = weight a s + (a 2 - a 1) := by
    have := hmoveX a
    omega
  have hwy : weight a y = weight a s + (a 3 - a 2) := by
    have := hmoveY a
    omega
  have hu0 : u 0 = s 0 := rfl
  have hu1 : u 1 = s 1 - 1 := rfl
  have hu2 : u 2 = s 2 := rfl
  have hu3 : u 3 = s 3 + 1 := rfl
  have hwu : weight a u = weight a s + (a 2 - a 1) + (a 3 - a 2) := by
    rw [weight_four, weight_four, hu0, hu1, hu2, hu3, Nat.cast_sub hs1, Nat.cast_add,
      Nat.cast_one]
    ring
  have h12 : a 1 < a 2 := ha (by decide)
  have h23 : a 2 < a 3 := ha (by decide)
  have hidx : weight idx u = weight idx s + 2 := by
    have hi0 : idx (0 : Fin 4) = 0 := rfl
    have hi1 : idx (1 : Fin 4) = 1 := rfl
    have hi2 : idx (2 : Fin 4) = 2 := rfl
    have hi3 : idx (3 : Fin 4) = 3 := rfl
    rw [weight_four, weight_four, hi0, hi1, hi2, hi3, hu0, hu1, hu2, hu3, Nat.cast_sub hs1,
      Nat.cast_add, Nat.cast_one]
    ring
  refine card_gt_of_diamond ha hr hh htotal hs hx hy hu ?_ ?_ ?_ ?_ ?_ hidx <;>
    omega

-- The weight as a function of the index weight when the middle capacities are one.
private def weightOfIdx (a : Fin 4 → ℤ) (h : ℕ) (v : ℤ) : ℤ :=
  a 0 * h + (a 2 - a 0) * ((v + 1) / 3) + (a 1 - a 0) * (v - 2 * ((v + 1) / 3))

-- With middle capacities one and equal outer gaps, the weight factors through the index weight.
private lemma card_eq_of_middle_one_of_outer_gaps_eq {a : Fin 4 → ℤ} (ha : StrictMono a)
    {r : Fin 4 → ℕ} (hr : ∀ i, 0 < r i) {h : ℕ} (hh : 0 < h) (htotal : h ≤ ∑ i, r i)
    (hr1 : r 1 = 1) (hr2 : r 2 = 1) (hgap : a 1 - a 0 = a 3 - a 2) :
    ((generalizedHFoldSumset a r h).card : ℤ) = yangChenBound r h := by
  obtain ⟨hlower, heq⟩ :=
    yangChen_card_generalizedHFoldSumset_ge_and_eq_indices r hr h hh htotal
  refine le_antisymm ?_ (hlower a ha)
  have key : ∀ s : Fin 4 → ℕ, Feasible r h s → weight a s = weightOfIdx a h (weight idx s) := by
    intro s hs
    have hi0 : idx (0 : Fin 4) = 0 := rfl
    have hi1 : idx (1 : Fin 4) = 1 := rfl
    have hi2 : idx (2 : Fin 4) = 2 := rfl
    have hi3 : idx (3 : Fin 4) = 3 := rfl
    have hsum_s : (s 0 : ℤ) + s 1 + s 2 + s 3 = h := by
      exact_mod_cast (feasible_four_iff.mp hs).2
    have hs1 : s 1 ≤ 1 := (hs.1 1).trans_eq hr1
    have hs2 : s 2 ≤ 1 := (hs.1 2).trans_eq hr2
    have hΨ : weight idx s = (s 1 : ℤ) + 2 * s 2 + 3 * s 3 := by
      rw [weight_four, hi0, hi1, hi2, hi3]
      ring
    have hq3 : (weight idx s + 1) / 3 = (s 2 : ℤ) + s 3 := by
      rw [hΨ]
      omega
    simp only [weightOfIdx]
    rw [weight_four, hq3, hΨ]
    linear_combination a 0 * hsum_s - ↑(s 3) * hgap
  have hle : (generalizedHFoldSumset a r h).card ≤
      (generalizedHFoldSumset idx r h).card := by
    have himage : generalizedHFoldSumset a r h =
        (generalizedHFoldSumset idx r h).image (weightOfIdx a h) := by
      rw [generalizedHFoldSumset_eq_image_coefficients,
        generalizedHFoldSumset_eq_image_coefficients, Finset.image_image]
      apply Finset.image_congr
      intro c hc
      have hΦc : (∑ i, (c i).val • a i) = weight a (fun i => (c i).val) := by
        simp only [weight, nsmul_eq_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      have hΨc : (∑ i, (c i).val • idx i) = weight idx (fun i => (c i).val) := by
        simp only [weight, nsmul_eq_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      have hsC : Feasible r h (fun i => (c i).val) :=
        ⟨fun i => Nat.le_of_lt_succ (c i).isLt, (Finset.mem_filter.mp hc).2⟩
      simpa only [Function.comp_apply, hΦc, hΨc] using key _ hsC
    rw [himage]
    exact Finset.card_image_le
  rw [← heq]
  exact_mod_cast hle

-- Four increasing integers with equal gaps form a progression of length four.
private lemma isAPOfLength_four_of_gaps_eq {a : Fin 4 → ℤ} (ha : StrictMono a)
    (h1 : a 1 - a 0 = a 2 - a 1) (h2 : a 2 - a 1 = a 3 - a 2) :
    (Set.range a).IsAPOfLength 4 := by
  have hns2 : (2 : ℕ) • (a 1 - a 0) = 2 * (a 1 - a 0) := by rw [nsmul_eq_mul]; norm_num
  have hns3 : (3 : ℕ) • (a 1 - a 0) = 3 * (a 1 - a 0) := by rw [nsmul_eq_mul]; norm_num
  refine ⟨a 0, a 1 - a 0, ?_, ?_⟩
  · rw [ENat.card_congr (Equiv.ofInjective _ ha.injective).symm,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    rfl
  · ext x
    change (∃ i, a i = x) ↔ ∃ n : ℕ, ∃ (_ : (n : ℕ∞) < 4),
      a 0 + n • (a 1 - a 0) = x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact ⟨0, by norm_num, by simp⟩
      · exact ⟨1, by norm_num, by simp⟩
      · refine ⟨2, by norm_num, ?_⟩
        change a 0 + 2 • (a 1 - a 0) = a 2
        rw [hns2]
        omega
      · refine ⟨3, by norm_num, ?_⟩
        change a 0 + 3 • (a 1 - a 0) = a 3
        rw [hns3]
        omega
    · rintro ⟨n, hn, rfl⟩
      have hn' : n < 4 := by exact_mod_cast hn
      interval_cases n
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨2, by rw [hns2]; omega⟩
      · exact ⟨3, by rw [hns3]; omega⟩

-- A four-term progression range has equal gaps.
private lemma gaps_eq_of_isAPOfLength_four {a : Fin 4 → ℤ} (ha : StrictMono a)
    (hap : (Set.range a).IsAPOfLength 4) :
    a 1 - a 0 = a 2 - a 1 ∧ a 2 - a 1 = a 3 - a 2 := by
  have hlo : a 0 < a 1 := ha (by decide)
  have hmid : a 1 < a 2 := ha (by decide)
  have hhi : a 2 < a 3 := ha (by decide)
  obtain ⟨b, d, hb⟩ := hap.eq
  have hterm (i : Fin 4) :
      a i = b ∨ a i = b + d ∨ a i = b + 2 * d ∨ a i = b + 3 * d := by
    have hm : a i ∈ Set.range a := Set.mem_range_self i
    rw [hb] at hm
    obtain ⟨n, hn, he⟩ := hm
    have hn' : n < 4 := by exact_mod_cast hn
    interval_cases n
    · simp only [nsmul_eq_mul, Nat.cast_zero, zero_mul, add_zero] at he
      exact Or.inl he.symm
    · simp only [nsmul_eq_mul, Nat.cast_one, one_mul] at he
      exact Or.inr (Or.inl he.symm)
    · simp only [nsmul_eq_mul] at he
      norm_num at he
      exact Or.inr (Or.inr (Or.inl he.symm))
    · simp only [nsmul_eq_mul] at he
      norm_num at he
      exact Or.inr (Or.inr (Or.inr he.symm))
  rcases hterm 0 with h0 | h0 | h0 | h0 <;> rcases hterm 1 with h1 | h1 | h1 | h1 <;>
    rcases hterm 2 with h2 | h2 | h2 | h2 <;> rcases hterm 3 with h3 | h3 | h3 | h3 <;> omega

-- Equal gaps give the consecutive-tuple count via an affine image.
private lemma card_eq_of_gaps_eq {a : Fin 4 → ℤ} (ha : StrictMono a)
    (r : Fin 4 → ℕ) (h : ℕ) (h1 : a 1 - a 0 = a 2 - a 1) (h2 : a 2 - a 1 = a 3 - a 2) :
    (generalizedHFoldSumset a r h).card = (generalizedHFoldSumset idx r h).card := by
  let g (x : ℤ) := a 0 * h + (a 1 - a 0) * x
  have hg {s : Fin 4 → ℕ} (hs : Feasible r h s) : weight a s = g (weight idx s) := by
    rw [weight_four_centered hs, weight_four]
    have ha2 : a 2 - a 0 = 2 * (a 1 - a 0) := by omega
    have ha3 : a 3 - a 0 = 3 * (a 1 - a 0) := by omega
    rw [ha2, ha3]
    change _ = a 0 * h + (a 1 - a 0) * (0 * s 0 + 1 * s 1 + 2 * s 2 + 3 * s 3)
    ring
  have himage : generalizedHFoldSumset a r h = (generalizedHFoldSumset idx r h).image g := by
    ext x
    simp only [mem_sumset, Finset.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨weight idx s, ⟨s, hs, rfl⟩, (hg hs).symm⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨s, hs, hg hs⟩
  rw [himage, Finset.card_image_of_injective]
  apply (add_right_injective (a 0 * h)).comp
  have h : a 0 < a 1 := ha (by decide)
  exact mul_right_injective₀ (show a 1 - a 0 ≠ 0 by omega)

end YangChenFour

open YangChenFour

/-- **Yang–Chen inverse theorem for four terms.** Let $a_0 < a_1 < a_2 < a_3$ be integers,
$A = \{a_0, a_1, a_2, a_3\}$, $\bar r = (r_0, r_1, r_2, r_3)$ positive integers and $h \ge 2$ an
integer with $h \le r_0 + r_1 + r_2 + r_3 - 2$, and let $L(\bar r, h)$ be the Yang–Chen bound.
If $r_1 = r_2 = 1$, then the generalized $h$-fold sumset $h^{(\bar r)}A$ has exactly
$L(\bar r, h)$ elements if and only if $a_1 - a_0 = a_3 - a_2$. If $r_1 \ge 2$ or $r_2 \ge 2$,
then $h^{(\bar r)}A$ has exactly $L(\bar r, h)$ elements if and only if $A$ is an arithmetic
progression of length $4$.

Source: Raj Kumar Mistri, *Subset and Subsequence Sums with Bounded Numbers of Terms*, INTEGERS 24
(2024), Article A116, Theorem 5 (Yang and Chen) (`integers-2024-A116-thm-5`). -/
public theorem yangChen_card_generalizedHFoldSumset_eq_four (a : Fin 4 → ℤ)
    (ha : StrictMono a) (r : Fin 4 → ℕ) (hr : ∀ i, 0 < r i) (h : ℕ) (hh : 2 ≤ h)
    (hhr : h + 2 ≤ r 0 + r 1 + r 2 + r 3) :
    (r 1 = 1 → r 2 = 1 → (((generalizedHFoldSumset a r h).card : ℤ) = yangChenBound r h ↔
      a 1 - a 0 = a 3 - a 2)) ∧
    (2 ≤ r 1 ∨ 2 ≤ r 2 → (((generalizedHFoldSumset a r h).card : ℤ) = yangChenBound r h ↔
      (Set.range a).IsAPOfLength 4)) := by
  have htotal : h ≤ ∑ i, r i := by rw [Fin.sum_univ_four]; omega
  have heq := (yangChen_card_generalizedHFoldSumset_ge_and_eq_indices r hr h
    (by omega) htotal).2
  change ((generalizedHFoldSumset idx r h).card : ℤ) = yangChenBound r h at heq
  constructor
  · intro hr1 hr2
    constructor
    · intro hcard
      by_contra hgap
      have hlt := card_gt_of_outer_gaps_ne ha hr hh hhr hgap
      omega
    · intro hgap
      exact card_eq_of_middle_one_of_outer_gaps_eq ha hr (by omega) htotal hr1 hr2 hgap
  · intro hr12
    constructor
    · intro hcard
      have hd13 : a 1 - a 0 = a 3 - a 2 := by
        by_contra hgap
        have hlt := card_gt_of_outer_gaps_ne ha hr hh hhr hgap
        omega
      rcases hr12 with hr1 | hr2
      · have hd12 : a 1 - a 0 = a 2 - a 1 := by
          by_contra hgap
          have hlt := card_gt_of_left_gaps_ne ha hr hh hhr hr1 hgap
          omega
        exact isAPOfLength_four_of_gaps_eq ha hd12 (hd12.symm.trans hd13)
      · have hd23 : a 2 - a 1 = a 3 - a 2 := by
          by_contra hgap
          have hlt := card_gt_of_right_gaps_ne ha hr hh hhr hr2 hgap
          omega
        exact isAPOfLength_four_of_gaps_eq ha (hd13.trans hd23.symm) hd23
    · intro hap
      obtain ⟨hd12, hd23⟩ := gaps_eq_of_isAPOfLength_four ha hap
      rw [card_eq_of_gaps_eq ha r h hd12 hd23]
      exact heq

end MetaMathlibExt
