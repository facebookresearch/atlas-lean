/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import MathlibExt.Combinatorics.AP.Basic
public import MathlibExt.Combinatorics.Additive.BoundedSubsetSums

/-!
# The Yang–Chen lower bound for generalized sumsets

For positive multiplicities `r` and `0 < h ≤ ∑ i, r i`, moving one summand to the next index
proves the Yang–Chen lower bound on the cardinality of the generalized `h`-fold sumset of any
strictly increasing tuple of integers. The consecutive tuple starting at zero attains the bound.

For at least five terms and `2 ≤ h ≤ ∑ i, r i - 2`, a sumset of the smallest size forces every sum
to depend only on the index weight of its coefficients. Moving one summand up at either of two
positions at least two apart then gives sums of equal index weight, so those two gaps agree, and
with at least four gaps all of them agree: equality holds exactly for arithmetic progressions.

## References

* Quan-Hui Yang and Yong-Gao Chen, *On the cardinality of general h-fold sumsets*,
  European Journal of Combinatorics 47 (2015), pp. 103–114, Sections 2–3
  (the bound and the three-term inverse theorem).
* Raj Kumar Mistri, *Subset and Subsequence Sums with Bounded Numbers of Terms*,
  INTEGERS 24 (2024), Article A116, pp. 1–35, Theorems 2–4 (Theorem 4 on p. 4).
-/

namespace MetaMathlibExt

namespace YangChen

variable {k : ℕ}

private def Feasible (r : Fin k → ℕ) (h : ℕ) (s : Fin k → ℕ) : Prop :=
  (∀ i, s i ≤ r i) ∧ ∑ i, s i = h

private def weight (a : Fin k → ℤ) (s : Fin k → ℕ) : ℤ := ∑ i, a i * s i

private abbrev idx (i : Fin k) : ℤ := i.val

private lemma mem_sumset {a : Fin k → ℤ} {r : Fin k → ℕ} {h : ℕ} {x : ℤ} :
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
private lemma weight_le_of_packed {r s t : Fin k → ℕ} {h : ℕ} {a : Fin k → ℤ} (c : ℤ)
    (hs : Feasible r h s) (ht : Feasible r h t)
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

private def capacity (e : Equiv.Perm (Fin k)) (r : Fin k → ℕ) (n : ℕ) : ℕ :=
  ∑ i : Fin k with (e i).val < n, r i

private def cutoff (e : Equiv.Perm (Fin k)) (r : Fin k → ℕ) (h : ℕ) : ℕ :=
  Nat.findGreatest (fun n => capacity e r n ≤ h) k

-- Fill the coordinates in the order prescribed by e, with at most one partial coordinate.
private lemma exists_packed (e : Equiv.Perm (Fin k)) (r : Fin k → ℕ) (h : ℕ)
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

private lemma weight_neg (a : Fin k → ℤ) (s : Fin k → ℕ) :
    weight (-a) s = -weight a s := by simp [weight]

-- Unless the rightmost packing has been reached, one occupied coordinate has room to its right.
private lemma exists_adjacent {r s t : Fin k → ℕ} {h : ℕ} (hr : ∀ i, 0 < r i)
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

private lemma move_one {r s : Fin k → ℕ} {h : ℕ} (hs : Feasible r h s)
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

private lemma count_steps {r t : Fin k → ℕ} {h : ℕ} {a : Fin k → ℤ}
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
private lemma feasible_compl {r s : Fin k → ℕ} {h : ℕ} (hs : Feasible r h s) :
    Feasible r ((∑ i, r i) - h) (r - s) :=
  ⟨fun i => Nat.sub_le .., by
    change ∑ i, (r i - s i) = _
    rw [Finset.sum_tsub_distrib _ (fun i _ => hs.1 i), hs.2]⟩

private lemma weight_compl {r s : Fin k → ℕ} {h : ℕ} (hs : Feasible r h s) (a : Fin k → ℤ) :
    weight a (r - s) = weight a r - weight a s := by
  simp only [weight, Pi.sub_apply, Nat.cast_sub (hs.1 _), mul_sub, Finset.sum_sub_distrib]

private lemma count_steps_below {r s t : Fin k → ℕ} {h : ℕ} {a : Fin k → ℤ}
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

private lemma feasible_three_iff {r s : Fin 3 → ℕ} {h : ℕ} :
    Feasible r h s ↔ (∀ i, s i ≤ r i) ∧ s 0 + s 1 + s 2 = h := by
  rw [Feasible, Fin.sum_univ_three]

private lemma weight_three (a : Fin 3 → ℤ) (s : Fin 3 → ℕ) :
    weight a s = a 0 * s 0 + a 1 * s 1 + a 2 * s 2 := by
  simp only [weight, Fin.sum_univ_three]

private lemma weight_three_centered {a : Fin 3 → ℤ} {r s : Fin 3 → ℕ} {h : ℕ}
    (hs : Feasible r h s) :
    weight a s = a 0 * h + (a 1 - a 0) * s 1 + (a 2 - a 0) * s 2 := by
  have hsum : (s 0 : ℤ) + s 1 + s 2 = h := by exact_mod_cast (feasible_three_iff.mp hs).2
  rw [weight_three, ← hsum]
  ring

-- With at most one middle term, increasing the last coefficient dominates any middle change.
private lemma weight_inj_of_middle_one {a : Fin 3 → ℤ} {r s t : Fin 3 → ℕ} {h : ℕ}
    (ha : StrictMono a) (hr : r 1 = 1) (hs : Feasible r h s) (ht : Feasible r h t)
    (he : weight a s = weight a t) : s = t := by
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have lt_of_last_lt {u v : Fin 3 → ℕ} (hu : Feasible r h u) (hv : Feasible r h v)
      (hlt : u 2 < v 2) : weight a u < weight a v := by
    have hu1 : (u 1 : ℤ) ≤ 1 := by exact_mod_cast (hu.1 1).trans_eq hr
    have h2 : (u 2 : ℤ) + 1 ≤ v 2 := by exact_mod_cast hlt
    rw [weight_three_centered hu, weight_three_centered hv]
    have hb := mul_le_mul_of_nonneg_left h2 (show 0 ≤ a 2 - a 0 by omega)
    have hc := mul_le_mul_of_nonneg_left hu1 (show 0 ≤ a 1 - a 0 by omega)
    have hd := mul_nonneg (show 0 ≤ a 1 - a 0 by omega) (Int.natCast_nonneg (v 1))
    linarith
  have he2 : s 2 = t 2 := by
    rcases lt_trichotomy (s 2) (t 2) with hl | he | hl
    · exact ((lt_of_last_lt hs ht hl).ne he).elim
    · exact he
    · exact ((lt_of_last_lt ht hs hl).ne he.symm).elim
  rw [weight_three_centered hs, weight_three_centered ht, he2] at he
  have he1 : s 1 = t 1 := by
    have hmul : (a 1 - a 0) * s 1 = (a 1 - a 0) * t 1 := by omega
    exact_mod_cast mul_left_cancel₀ (show a 1 - a 0 ≠ 0 by omega) hmul
  have he0 : s 0 = t 0 := by
    have hs := (feasible_three_iff.mp hs).2
    have ht := (feasible_three_iff.mp ht).2
    omega
  funext i
  fin_cases i <;> assumption

private lemma card_sumset_eq_indices_of_middle_one (a : Fin 3 → ℤ) (ha : StrictMono a)
    (r : Fin 3 → ℕ) (h : ℕ) (hr : r 1 = 1) :
    (generalizedHFoldSumset a r h).card = (generalizedHFoldSumset idx r h).card := by
  let S := Finset.univ.filter fun s : (i : Fin 3) → Fin (r i + 1) => ∑ i, (s i).val = h
  have hS {s} (hs : s ∈ S) : Feasible r h (fun i => (s i).val) :=
    ⟨fun i => Nat.le_of_lt_succ (s i).isLt, (Finset.mem_filter.mp hs).2⟩
  have hcard (b : Fin 3 → ℤ) (hb : StrictMono b) :
      (generalizedHFoldSumset b r h).card = S.card := by
    rw [generalizedHFoldSumset_eq_image_coefficients, Finset.card_image_iff]
    intro s hs t ht he
    have he' := weight_inj_of_middle_one hb hr (hS hs) (hS ht) (by
      simpa only [weight, nsmul_eq_mul, mul_comm] using he)
    exact funext fun i => Fin.ext (congrFun he' i)
  exact (hcard a ha).trans (hcard idx (fun _ _ hij => by exact_mod_cast hij)).symm

private lemma card_sumset_eq_indices_of_gaps_eq {a : Fin 3 → ℤ} (ha : StrictMono a)
    (r : Fin 3 → ℕ) (h : ℕ) (hgap : a 1 - a 0 = a 2 - a 1) :
    (generalizedHFoldSumset a r h).card = (generalizedHFoldSumset idx r h).card := by
  let g (x : ℤ) := a 0 * h + (a 1 - a 0) * x
  have hg {s : Fin 3 → ℕ} (hs : Feasible r h s) : weight a s = g (weight idx s) := by
    rw [weight_three_centered hs, weight_three]
    have ha2 : a 2 - a 0 = 2 * (a 1 - a 0) := by omega
    rw [ha2]
    change _ = a 0 * h + (a 1 - a 0) * (0 * s 0 + 1 * s 1 + 2 * s 2)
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

-- Two legal adjacent moves have a common endpoint (moving directly from 0 to 2).
private lemma card_sumset_gt_indices_of_gaps_ne {a : Fin 3 → ℤ} (ha : StrictMono a)
    {r : Fin 3 → ℕ} (hr : ∀ i, 0 < r i) {h : ℕ} (hh : 2 ≤ h)
    (hhr : h + 2 ≤ r 0 + r 1 + r 2) (hr1 : 2 ≤ r 1)
    (hgap : a 1 - a 0 ≠ a 2 - a 1) :
    (generalizedHFoldSumset idx r h).card < (generalizedHFoldSumset a r h).card := by
  have hr0 := hr 0
  have hr2 := hr 2
  have htotal : h < ∑ i, r i := by rw [Fin.sum_univ_three]; omega
  let r' : Fin 3 → ℕ := ![r 0 - 1, r 1 - 2, r 2 - 1]
  have hcap : h - 2 ≤ ∑ i, r' i := by
    simp [Fin.sum_univ_three, r']
    omega
  obtain ⟨t, ht, _, _⟩ := exists_packed (Equiv.refl _) r' (h - 2) hcap idx 0 (by simp)
  let s : Fin 3 → ℕ := ![t 0 + 1, t 1 + 1, t 2]
  have ht0 : t 0 ≤ r 0 - 1 := ht.1 0
  have ht1 : t 1 ≤ r 1 - 2 := ht.1 1
  have ht2 : t 2 ≤ r 2 - 1 := ht.1 2
  have hs : Feasible r h s := by
    refine feasible_three_iff.mpr ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [s] <;> omega
    · have hsum := (feasible_three_iff.mp ht).2
      simp [s]
      omega
  obtain ⟨x, hx, hmoveX⟩ := move_one hs (show (0 : Fin 3) ≠ 1 by decide)
    (show 0 < s 0 by simp [s]) (show s 1 < r 1 by simp [s]; omega)
  obtain ⟨y, hy, hmoveY⟩ := move_one hs (show (1 : Fin 3) ≠ 2 by decide)
    (show 0 < s 1 by simp [s]) (show s 2 < r 2 by simp [s]; omega)
  obtain ⟨u, hu, hmoveU⟩ := move_one hs (show (0 : Fin 3) ≠ 2 by decide)
    (show 0 < s 0 by simp [s]) (show s 2 < r 2 by simp [s]; omega)
  obtain ⟨lo, hlo, _, hmin⟩ := exists_packed (Equiv.refl _) r h htotal.le idx 0 (by simp)
  obtain ⟨hi, hhi, _, hmax⟩ := exists_packed Fin.revPerm r h htotal.le (-idx) (1 - 3) (by
    intro i
    simp only [Pi.neg_apply, idx, Fin.revPerm_apply, Fin.val_rev]
    omega)
  simp only [weight_neg, neg_le_neg_iff] at hmax
  have hsrank := hmin s hs
  have hurank := hmax u hu
  have hgaprank : weight idx u = weight idx s + 2 := by
    have he := hmoveU idx
    change weight idx u + 0 = weight idx s + 2 at he
    omega
  let n := (weight idx s - weight idx lo).toNat
  let m := (weight idx hi - weight idx u).toNat
  have hL := count_steps_below hr htotal ha hs hlo n (by dsimp [n]; omega)
  have hU := count_steps hr (by omega) ha hhi m u hu (by dsimp [m]; omega)
  let S := generalizedHFoldSumset a r h
  let L := S.filter fun v => v ≤ weight a s
  let U := S.filter fun v => weight a u ≤ v
  have h01 : a 0 < a 1 := ha (by decide)
  have h12 : a 1 < a 2 := ha (by decide)
  have hsx := hmoveX a
  have hsy := hmoveY a
  have hsu := hmoveU a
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
  have hX := hmiddle (weight a x) (by omega) (by omega)
  have hY := hmiddle (weight a y) (by omega) (by omega)
  have hXY : weight a x ≠ weight a y := by omega
  have hsub : insert (weight a x) (insert (weight a y) (L ∪ U)) ⊆ S := by
    refine Finset.insert_subset_iff.mpr ⟨mem_sumset.mpr ⟨x, hx, rfl⟩, ?_⟩
    exact Finset.insert_subset_iff.mpr ⟨mem_sumset.mpr ⟨y, hy, rfl⟩,
      Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..)⟩
  have hcount := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simpa [hXY] using hX),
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

end YangChen

open YangChen

/-- **Sharp Yang–Chen bound with a consecutive extremizer.** For positive multiplicities `r` and
`0 < h ≤ ∑ i, r i`, the generalized `h`-fold sumset of any strictly increasing integer tuple
has at least `yangChenBound r h` elements. The tuple `a i = i.val` attains equality, including in
the one-term case `h = 1`. -/
public theorem yangChen_card_generalizedHFoldSumset_ge_and_eq_indices {k : ℕ} (r : Fin k → ℕ)
    (hr : ∀ i, 0 < r i) (h : ℕ) (hh : 0 < h) (hhr : h ≤ ∑ i, r i) :
    (∀ a : Fin k → ℤ, StrictMono a →
      yangChenBound r h ≤ (generalizedHFoldSumset a r h).card) ∧
    ((generalizedHFoldSumset (fun i => (i.val : ℤ)) r h).card : ℤ) = yangChenBound r h := by
  let m := cutoff (Equiv.refl _) r h
  let n := cutoff Fin.revPerm r h
  obtain ⟨lo, hlo, hlo_val, hlo_min⟩ := exists_packed (Equiv.refl _) r h hhr idx 0 (by simp)
  obtain ⟨hi, hhi, hhi_val, hhi_min⟩ := exists_packed Fin.revPerm r h hhr (-idx) (1 - k) (by
    intro i
    simp only [Pi.neg_apply, idx, Fin.revPerm_apply, Fin.val_rev]
    omega)
  simp only [weight_neg, neg_le_neg_iff] at hhi_min
  have suffix (v : ℕ) : (Finset.univ.filter fun i : Fin k => (Fin.revPerm i).val < v) =
      Finset.univ.filter fun i : Fin k => k - v ≤ i.val := by
    apply Finset.filter_congr
    intro i _
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  have hcap (v : ℕ) : capacity Fin.revPerm r v = ∑ i : Fin k with k - v ≤ i.val, r i := by
    rw [capacity, suffix]
  have hcut : n = Nat.findGreatest (fun v => (∑ i : Fin k with k - v ≤ i.val, r i) ≤ h) k := by
    simp only [n, cutoff, hcap]
  have hn : n ≤ k := Nat.findGreatest_le _
  have hedge : ((k - n : ℕ) : ℤ) - 1 = -((n : ℤ) + (1 - k)) := by omega
  have hbound : yangChenBound r h = weight idx hi - weight idx lo + 1 := by
    change weight idx lo = _ + ((h : ℤ) - capacity _ r m) * ((m : ℤ) + 0) at hlo_val
    change weight (-idx) hi = (∑ i : Fin k with (Fin.revPerm i).val < n, _) +
      ((h : ℤ) - capacity _ r n) * ((n : ℤ) + (1 - k)) at hhi_val
    simp only [weight_neg, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, suffix, hcap] at hhi_val
    simp only [Equiv.refl_apply, add_zero] at hlo_val
    dsimp only [yangChenBound]
    rw [← hcut, hedge, mul_neg]
    let leftSum := ∑ i : Fin k with i.val < m, idx i * r i
    let rightSum := ∑ i : Fin k with k - n ≤ i.val, idx i * r i
    change weight idx lo = leftSum + ((h : ℤ) - capacity (Equiv.refl _) r m) * m at hlo_val
    change -weight idx hi = -rightSum + _ at hhi_val
    change rightSum - leftSum + _ - (((h : ℤ) - capacity (Equiv.refl _) r m) * m) + 1 = _
    omega
  have lower (a : Fin k → ℤ) (ha : StrictMono a) :
      yangChenBound r h ≤ (generalizedHFoldSumset a r h).card := by
    have hle := hlo_min hi hhi
    have hsteps := count_steps hr hh ha hhi (weight idx hi - weight idx lo).toNat lo hlo
      (by omega)
    have hcard := Finset.card_filter_le (generalizedHFoldSumset a r h) (fun x => weight a lo ≤ x)
    omega
  have hmono : StrictMono (idx (k := k)) := fun _ _ hij => by exact_mod_cast hij
  refine ⟨lower, le_antisymm ?_ (lower idx hmono)⟩
  change ((generalizedHFoldSumset idx r h).card : ℤ) ≤ yangChenBound r h
  have hsub : generalizedHFoldSumset idx r h ⊆ Finset.Icc (weight idx lo) (weight idx hi) := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := mem_sumset.mp hx
    exact Finset.mem_Icc.mpr ⟨hlo_min s hs, hhi_min s hs⟩
  have hcard := Finset.card_le_card hsub
  rw [Int.card_Icc] at hcard
  have := hlo_min hi hhi
  omega

/-- **Yang–Chen lower bound for generalized $h$-fold sumsets.** Let $k, h \in \mathbb{N}$ and let
$\bar r = (r_0, \dots, r_{k-1})$ be positive integers with $2 \le h \le r_0 + \dots + r_{k-1}$, and
let $L(\bar r, h)$ be the Yang–Chen bound. For all integers $a_0 < a_1 < \dots < a_{k-1}$, the
generalized $h$-fold sumset $h^{(\bar r)}A$ of $A = (a_0, \dots, a_{k-1})$ has at least
$L(\bar r, h)$ elements; and there exist integers $a_0 < a_1 < \dots < a_{k-1}$ for which
$h^{(\bar r)}A$ has exactly $L(\bar r, h)$ elements.

Source: Raj Kumar Mistri, *Subset and Subsequence Sums with Bounded Numbers of Terms*, INTEGERS 24
(2024), Article A116, Theorem 2 (Yang and Chen) (`integers-2024-A116-thm-2`). -/
public theorem yangChen_card_generalizedHFoldSumset_ge {k : ℕ} (r : Fin k → ℕ)
    (hr : ∀ i, 0 < r i) (h : ℕ) (hh : 2 ≤ h) (hhr : h ≤ ∑ i, r i) :
    (∀ a : Fin k → ℤ, StrictMono a →
      yangChenBound r h ≤ (generalizedHFoldSumset a r h).card) ∧
    ∃ a : Fin k → ℤ, StrictMono a ∧
      ((generalizedHFoldSumset a r h).card : ℤ) = yangChenBound r h := by
  obtain ⟨hlower, heq⟩ :=
    yangChen_card_generalizedHFoldSumset_ge_and_eq_indices r hr h (by omega) hhr
  have hmono : StrictMono (idx (k := k)) := fun _ _ hij => by exact_mod_cast hij
  exact ⟨hlower, idx, hmono, heq⟩

/-- **Yang–Chen inverse theorem for three terms.** Let $a_0 < a_1 < a_2$ be integers,
$A = \{a_0, a_1, a_2\}$, $\bar r = (r_0, r_1, r_2)$ positive integers and $h \ge 2$ an integer
with $h \le r_0 + r_1 + r_2 - 2$, and let $L(\bar r, h)$ be the Yang–Chen bound. If $r_1 = 1$,
then the generalized $h$-fold sumset $h^{(\bar r)}A$ has exactly $L(\bar r, h)$ elements. If
$r_1 \ge 2$, then $h^{(\bar r)}A$ has exactly $L(\bar r, h)$ elements if and only if $A$ is an
arithmetic progression of length $3$.

Source: Raj Kumar Mistri, *Subset and Subsequence Sums with Bounded Numbers of Terms*, INTEGERS 24
(2024), Article A116, Theorem 4 (Yang and Chen) (`integers-2024-A116-thm-4`). -/
public theorem yangChen_card_generalizedHFoldSumset_eq_three (a : Fin 3 → ℤ)
    (ha : StrictMono a) (r : Fin 3 → ℕ) (hr : ∀ i, 0 < r i) (h : ℕ) (hh : 2 ≤ h)
    (hhr : h + 2 ≤ r 0 + r 1 + r 2) :
    (r 1 = 1 → ((generalizedHFoldSumset a r h).card : ℤ) = yangChenBound r h) ∧
    (2 ≤ r 1 → (((generalizedHFoldSumset a r h).card : ℤ) = yangChenBound r h ↔
      (Set.range a).IsAPOfLength 3)) := by
  have htotal : h ≤ ∑ i, r i := by rw [Fin.sum_univ_three]; omega
  have heq := (yangChen_card_generalizedHFoldSumset_ge_and_eq_indices r hr h
    (by omega) htotal).2
  constructor
  · intro hr1
    rw [card_sumset_eq_indices_of_middle_one a ha r h hr1]
    exact heq
  · intro hr1
    rw [Set.IsAPOfLength.range_fin_three_iff ha]
    constructor
    · intro hcard
      by_contra hgap
      have hlt := card_sumset_gt_indices_of_gaps_ne ha hr hh hhr hr1 hgap
      change ((generalizedHFoldSumset idx r h).card : ℤ) = yangChenBound r h at heq
      omega
    · intro hgap
      rw [card_sumset_eq_indices_of_gaps_eq ha r h hgap]
      exact heq

namespace YangChen

variable {k : ℕ}

-- Splitting a finite set of integers at one of its elements counts that element twice.
private lemma card_filter_le_add_card_filter_ge (S : Finset ℤ) {v : ℤ} (hv : v ∈ S) :
    (S.filter fun x => x ≤ v).card + (S.filter fun x => v ≤ x).card = S.card + 1 := by
  have hunion : (S.filter fun x => x ≤ v) ∪ (S.filter fun x => v ≤ x) = S := by
    rw [← Finset.filter_or]
    exact Finset.filter_true_of_mem fun x _ => le_total x v
  have hinter : (S.filter fun x => x ≤ v) ∩ (S.filter fun x => v ≤ x) = {v} := by
    rw [← Finset.filter_and]
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨-, h1, h2⟩
      exact le_antisymm h1 h2
    · rintro rfl
      exact ⟨hv, le_rfl, le_rfl⟩
  have := Finset.card_union_add_card_inter (S.filter fun x => x ≤ v) (S.filter fun x => v ≤ x)
  rw [hunion, hinter, Finset.card_singleton] at this
  omega

-- When the sumset is no larger than for the indices, every sum is determined by the index
-- weight of its coefficients: it is the sum at that position of the chain between the packings.
private lemma weight_eq_of_card_le {r : Fin k → ℕ} {h : ℕ} {a : Fin k → ℤ}
    (hr : ∀ i, 0 < r i) (hh : 0 < h) (hhr : h < ∑ i, r i) (ha : StrictMono a)
    (hcard : (generalizedHFoldSumset a r h).card ≤ (generalizedHFoldSumset idx r h).card)
    {s t : Fin k → ℕ} (hs : Feasible r h s) (ht : Feasible r h t)
    (hst : weight idx s = weight idx t) : weight a s = weight a t := by
  obtain ⟨lo, hlo, -, hlo_min⟩ := exists_packed (Equiv.refl _) r h hhr.le idx 0 (by simp)
  obtain ⟨hi, hhi, -, hhi_min⟩ := exists_packed Fin.revPerm r h hhr.le (-idx) (1 - k) (by
    intro i
    simp only [Pi.neg_apply, idx, Fin.revPerm_apply, Fin.val_rev]
    omega)
  simp only [weight_neg, neg_le_neg_iff] at hhi_min
  have hidx : ((generalizedHFoldSumset idx r h).card : ℤ) ≤
      weight idx hi - weight idx lo + 1 := by
    have hsub : generalizedHFoldSumset idx r h ⊆
        Finset.Icc (weight idx lo) (weight idx hi) := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := mem_sumset.mp hx
      exact Finset.mem_Icc.mpr ⟨hlo_min u hu, hhi_min u hu⟩
    have := Finset.card_le_card hsub
    rw [Int.card_Icc] at this
    have := hlo_min hi hhi
    omega
  have mem (v : Fin k → ℕ) (hv : Feasible r h v) : weight a v ∈ generalizedHFoldSumset a r h :=
    mem_sumset.mpr ⟨v, hv, rfl⟩
  have below (v : Fin k → ℕ) (hv : Feasible r h v) :
      (((generalizedHFoldSumset a r h).filter fun x => x ≤ weight a v).card : ℤ) =
        weight idx v - weight idx lo + 1 := by
    have hlv := hlo_min v hv
    have hvh := hhi_min v hv
    have h1 := count_steps_below hr hhr ha hv hlo (weight idx v - weight idx lo).toNat
      (by omega)
    have h2 := count_steps hr hh ha hhi (weight idx hi - weight idx v).toNat v hv (by omega)
    have h3 := card_filter_le_add_card_filter_ge (generalizedHFoldSumset a r h) (mem v hv)
    have h4 : ((generalizedHFoldSumset a r h).card : ℤ) ≤
        (generalizedHFoldSumset idx r h).card := by exact_mod_cast hcard
    omega
  have hlt (u v : Fin k → ℕ) (hv : Feasible r h v) (huv : weight a u < weight a v) :
      ((generalizedHFoldSumset a r h).filter fun x => x ≤ weight a u).card <
        ((generalizedHFoldSumset a r h).filter fun x => x ≤ weight a v).card := by
    apply Finset.card_lt_card
    apply (Finset.ssubset_iff_of_subset (Finset.monotone_filter_right _ fun _ _ hx =>
      hx.trans huv.le)).mpr
    exact ⟨weight a v, Finset.mem_filter.mpr ⟨mem v hv, le_rfl⟩,
      fun hx => huv.not_ge (Finset.mem_filter.mp hx).2⟩
  have hs' := below s hs
  have ht' := below t ht
  rcases lt_trichotomy (weight a s) (weight a t) with hlt' | heq | hlt'
  · have := hlt s t ht hlt'
    omega
  · exact heq
  · have := hlt t s hs hlt'
    omega

-- In the equality case, moving one unit up at either of two positions at least two apart gives
-- sums of the same index weight, so the two gaps agree.
private lemma gap_eq_of_card_le {r : Fin k → ℕ} {h : ℕ} {a : Fin k → ℤ}
    (hr : ∀ i, 0 < r i) (hh : 2 ≤ h) (hhr : h + 2 ≤ ∑ i, r i) (ha : StrictMono a)
    (hcard : (generalizedHFoldSumset a r h).card ≤ (generalizedHFoldSumset idx r h).card)
    (i i' j j' : Fin k) (hi' : i'.val = i.val + 1) (hj' : j'.val = j.val + 1)
    (hij : i.val + 2 ≤ j.val) :
    a i' - a i = a j' - a j := by
  have ne (x y : Fin k) (hxy : x.val ≠ y.val) : x ≠ y := fun e => hxy (congrArg Fin.val e)
  have hone (x : Fin k) : (∑ l : Fin k, if l.val = x.val then 1 else 0) = 1 := by
    simp [Fin.val_inj]
  let ind : Fin k → ℕ := fun l => (if l.val = i.val then 1 else 0) +
    (if l.val = j.val then 1 else 0) + (if l.val = i'.val then 1 else 0) +
    (if l.val = j'.val then 1 else 0)
  have hind (l : Fin k) : ind l ≤ 1 := by
    simp only [ind]
    split_ifs <;> omega
  let c : Fin k → ℕ := fun l => r l - ind l
  have hsumc : ∑ l, c l + 4 = ∑ l, r l := by
    have h1 (l : Fin k) : c l + ind l = r l := by
      have := hind l
      have := hr l
      simp only [c]
      omega
    have h2 : ∑ l, ind l = 4 := by simp only [ind, Finset.sum_add_distrib, hone]
    rw [← h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => h1 l
  obtain ⟨s', hs', -, -⟩ := exists_packed (Equiv.refl _) c (h - 2) (by omega) idx 0 (by simp)
  let s : Fin k → ℕ := fun l => s' l + (if l.val = i.val then 1 else 0) +
    (if l.val = j.val then 1 else 0)
  have hs : Feasible r h s := by
    constructor
    · intro l
      have hl := hs'.1 l
      have hrl := hr l
      simp only [c, ind] at hl
      simp only [s]
      split_ifs at hl ⊢ <;> omega
    · have hsum := hs'.2
      simp only [s, Finset.sum_add_distrib, hone]
      omega
  have room (l : Fin k) (hl : l.val = i'.val ∨ l.val = j'.val) : s l < r l := by
    have hl' := hs'.1 l
    have hrl := hr l
    simp only [c, ind] at hl'
    simp only [s]
    split_ifs at hl' ⊢ <;> omega
  have hsi : 0 < s i := by
    simp only [s]
    split_ifs <;> omega
  have hsj : 0 < s j := by
    simp only [s]
    split_ifs <;> omega
  obtain ⟨u, hu, hmu⟩ := move_one hs (ne i i' (by omega)) hsi (room i' (Or.inl rfl))
  obtain ⟨v, hv, hmv⟩ := move_one hs (ne j j' (by omega)) hsj (room j' (Or.inr rfl))
  have hwu := hmu idx
  have hwv := hmv idx
  change weight idx u + (i.val : ℤ) = weight idx s + (i'.val : ℤ) at hwu
  change weight idx v + (j.val : ℤ) = weight idx s + (j'.val : ℤ) at hwv
  have hw := weight_eq_of_card_le hr (by omega) (by omega) ha hcard hu hv (by omega)
  have hau := hmu a
  have hav := hmv a
  omega

-- In the equality case with at least five terms, every gap equals the first one.
private lemma gap_eq_first_of_card_le {r : Fin k → ℕ} {h : ℕ} {a : Fin k → ℤ} (hk : 5 ≤ k)
    (hr : ∀ i, 0 < r i) (hh : 2 ≤ h) (hhr : h + 2 ≤ ∑ i, r i) (ha : StrictMono a)
    (hcard : (generalizedHFoldSumset a r h).card ≤ (generalizedHFoldSumset idx r h).card)
    (n : ℕ) (hn : n + 1 < k) :
    a ⟨n + 1, hn⟩ - a ⟨n, by omega⟩ = a ⟨1, by omega⟩ - a ⟨0, by omega⟩ := by
  have gap := gap_eq_of_card_le hr hh hhr ha hcard
  rcases n with _ | _ | n
  · rfl
  · have e1 := gap ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩ rfl rfl
      (by simp)
    have e2 := gap ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩ rfl rfl
      (by simp)
    change a ⟨2, by omega⟩ - a ⟨1, by omega⟩ = a ⟨1, by omega⟩ - a ⟨0, by omega⟩
    omega
  · exact (gap ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨n + 2, by omega⟩ ⟨n + 3, hn⟩ rfl rfl
      (by simp)).symm

-- In the equality case with at least five terms, the terms form an arithmetic progression.
private lemma isAPOfLength_of_card_le {r : Fin k → ℕ} {h : ℕ} {a : Fin k → ℤ} (hk : 5 ≤ k)
    (hr : ∀ i, 0 < r i) (hh : 2 ≤ h) (hhr : h + 2 ≤ ∑ i, r i) (ha : StrictMono a)
    (hcard : (generalizedHFoldSumset a r h).card ≤ (generalizedHFoldSumset idx r h).card) :
    (Set.range a).IsAPOfLength k := by
  have hterm (n : ℕ) (hn : n < k) :
      a ⟨n, hn⟩ = a ⟨0, by omega⟩ + n * (a ⟨1, by omega⟩ - a ⟨0, by omega⟩) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hgap := gap_eq_first_of_card_le hk hr hh hhr ha hcard n hn
      have := ih (by omega)
      push_cast
      linarith
  refine ⟨a ⟨0, by omega⟩, a ⟨1, by omega⟩ - a ⟨0, by omega⟩, ?_, ?_⟩
  · rw [ENat.card_congr (Equiv.ofInjective _ ha.injective).symm,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  · ext x
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨i.val, by exact_mod_cast i.isLt, ?_⟩
      rw [nsmul_eq_mul]
      exact (hterm i.val i.isLt).symm
    · rintro ⟨n, hn, rfl⟩
      have hn' : n < k := by exact_mod_cast hn
      exact ⟨⟨n, hn'⟩, by rw [hterm n hn', nsmul_eq_mul]⟩

-- An increasing arithmetic progression indexed by `Fin k` is an affine image of the indices.
private lemma exists_affine_of_isAPOfLength {a : Fin k → ℤ} (ha : StrictMono a) (hk : 2 ≤ k)
    (hap : (Set.range a).IsAPOfLength k) : ∃ c e : ℤ, e ≠ 0 ∧ ∀ i, a i = c + e * idx i := by
  obtain ⟨b, d, hb⟩ := hap.eq
  have hrange : Set.range a = Set.range (fun n : Fin k => b + d * idx n) := by
    rw [hb]
    ext x
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨⟨n, by exact_mod_cast hn⟩, by simp [idx, mul_comm]⟩
    · rintro ⟨n, rfl⟩
      exact ⟨n.val, by exact_mod_cast n.isLt, by simp [idx, mul_comm]⟩
  have h01 : a ⟨0, by omega⟩ < a ⟨1, by omega⟩ := ha (Fin.mk_lt_mk.mpr (by omega))
  rcases lt_trichotomy d 0 with hd | hd | hd
  · let c := b + d * ((k : ℤ) - 1)
    have hg : StrictMono (fun n : Fin k => c + -d * idx n) := fun x y hxy => by
      have : (x.val : ℤ) < y.val := by exact_mod_cast hxy
      simp only [idx]
      nlinarith
    have hrev (n : Fin k) : b + d * idx n = c + -d * idx (Fin.rev n) := by
      simp only [c, idx, Fin.val_rev]
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hrange' : Set.range a = Set.range (fun n : Fin k => c + -d * idx n) := by
      rw [hrange]
      ext x
      constructor
      · rintro ⟨n, rfl⟩
        exact ⟨Fin.rev n, (hrev n).symm⟩
      · rintro ⟨n, rfl⟩
        refine ⟨Fin.rev n, ?_⟩
        change b + d * idx (Fin.rev n) = c + -d * idx n
        rw [hrev (Fin.rev n), Fin.rev_rev]
    exact ⟨c, -d, by omega, fun i =>
      congrFun ((StrictMono.range_inj_of_wellFoundedLT ha hg).mp hrange') i⟩
  · exfalso
    have hconst (i : Fin k) : a i = b := by
      obtain ⟨n, hn⟩ : a i ∈ Set.range (fun n : Fin k => b + d * idx n) :=
        hrange ▸ Set.mem_range_self i
      simpa [hd] using hn.symm
    have := hconst ⟨0, by omega⟩
    have := hconst ⟨1, by omega⟩
    omega
  · have hg : StrictMono (fun n : Fin k => b + d * idx n) := fun x y hxy => by
      have : (x.val : ℤ) < y.val := by exact_mod_cast hxy
      simp only [idx]
      nlinarith
    exact ⟨b, d, by omega, fun i =>
      congrFun ((StrictMono.range_inj_of_wellFoundedLT ha hg).mp hrange) i⟩

-- An affine image of the indices with nonzero slope has as many sums as the indices.
private lemma card_sumset_affine {r : Fin k → ℕ} {h : ℕ} (c e : ℤ) (he : e ≠ 0) :
    (generalizedHFoldSumset (fun i => c + e * idx i) r h).card =
      (generalizedHFoldSumset idx r h).card := by
  have hw (s : Fin k → ℕ) (hs : Feasible r h s) :
      weight (fun i => c + e * idx i) s = c * h + e * weight idx s := by
    have hsum : (∑ i, (s i : ℤ)) = h := by exact_mod_cast hs.2
    simp only [weight]
    rw [← hsum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have himg : generalizedHFoldSumset (fun i => c + e * idx i) r h =
      (generalizedHFoldSumset idx r h).image (fun x => c * h + e * x) := by
    ext x
    simp only [Finset.mem_image, mem_sumset]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨weight idx s, ⟨s, hs, rfl⟩, (hw s hs).symm⟩
    · rintro ⟨y, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨s, hs, hw s hs⟩
  rw [himg, Finset.card_image_of_injective _ fun x y hxy =>
    mul_left_cancel₀ he (add_left_cancel hxy)]

end YangChen

/-- **Yang–Chen inverse theorem for at least five terms.** Let $k \ge 5$ and $h \ge 2$ be integers,
let $\bar r = (r_0, \dots, r_{k-1})$ be positive integers with $h \le r_0 + \dots + r_{k-1} - 2$,
and let $L(\bar r, h)$ be the Yang–Chen bound. For all integers $a_0 < a_1 < \dots < a_{k-1}$,
with $A = \{a_0, \dots, a_{k-1}\}$, the generalized $h$-fold sumset $h^{(\bar r)}A$ has exactly
$L(\bar r, h)$ elements if and only if $A$ is an arithmetic progression of length $k$.

Source: Raj Kumar Mistri, *Subset and Subsequence Sums with Bounded Numbers of Terms*, INTEGERS 24
(2024), Article A116, Theorem 3 (Yang and Chen) (`integers-2024-A116-thm-3`). -/
public theorem yangChen_card_generalizedHFoldSumset_eq_iff_isAP {k : ℕ} (hk : 5 ≤ k)
    (r : Fin k → ℕ) (hr : ∀ i, 0 < r i) (h : ℕ) (hh : 2 ≤ h) (hhr : h + 2 ≤ ∑ i, r i)
    (a : Fin k → ℤ) (ha : StrictMono a) :
    ((generalizedHFoldSumset a r h).card : ℤ) = yangChenBound r h ↔
      (Set.range a).IsAPOfLength k := by
  have heq := (yangChen_card_generalizedHFoldSumset_ge_and_eq_indices r hr h (by omega)
    (by omega)).2
  change ((generalizedHFoldSumset idx r h).card : ℤ) = yangChenBound r h at heq
  constructor
  · intro hcard
    exact isAPOfLength_of_card_le hk hr hh hhr ha (by omega)
  · intro hap
    obtain ⟨c, e, he, hae⟩ := exists_affine_of_isAPOfLength ha (by omega) hap
    rw [show a = fun i => c + e * idx i from funext hae, card_sumset_affine c e he]
    exact heq

end MetaMathlibExt
