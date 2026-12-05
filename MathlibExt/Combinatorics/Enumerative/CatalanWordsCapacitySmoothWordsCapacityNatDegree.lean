/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.CatalanWordsCapacity
import MathlibExt.Combinatorics.Enumerative.CatalanGrowthAreaGenFun

/-!
# Maximum capacity of smooth words

This module proves the degree of the capacity distribution of smooth words of length
`4 * m + p`, for `1 ≤ m` and `p ≤ 3`, by bounding water depths and constructing a maximizing word.

## Reference

Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Theorem 5 (`integers-2025-A5-thm-5`).
-/

namespace MetaMathlibExt

private theorem depth_adjacent {n : ℕ} (w : Fin n → ℕ)
    (step : ∀ i j : Fin n, j.val = i.val + 1 → w j ≤ w i + 1 ∧ w i ≤ w j + 1)
    (i j : Fin n) (hij : j.val = i.val + 1) :
    let d := fun k : Fin n =>
      min ((Finset.univ.filter (· < k)).sup w) ((Finset.univ.filter (k < ·)).sup w) - w k
    d i ≤ d j + 1 ∧ d j ≤ d i + 1 := by
  let A := (Finset.univ.filter (· < i)).sup w
  let B := (Finset.univ.filter (j < ·)).sup w
  have hleft : (Finset.univ.filter (· < j)).sup w = max A (w i) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      by_cases hki : k < i
      · exact (Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hki⟩)).trans
          (le_max_left A (w i))
      · have e : k = i := Fin.ext (by omega)
        simpa only [e] using le_max_right A (w i)
    · apply max_le
      · apply Finset.sup_mono
        intro k hk
        simp only [Finset.mem_filter] at hk ⊢
        exact ⟨hk.1, by have := hk.2; omega⟩
      · exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩)
  have hright : (Finset.univ.filter (i < ·)).sup w = max (w j) B := by
    apply le_antisymm
    · apply Finset.sup_le
      intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      by_cases hjk : j < k
      · exact (Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hjk⟩)).trans
          (le_max_right (w j) B)
      · have e : k = j := Fin.ext (by omega)
        simpa only [e] using le_max_left (w j) B
    · apply max_le
      · exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩)
      · apply Finset.sup_mono
        intro k hk
        simp only [Finset.mem_filter] at hk ⊢
        exact ⟨hk.1, by have := hk.2; omega⟩
  dsimp only
  rw [hleft, hright]
  change min A (max (w j) B) - w i ≤ min (max A (w i)) B - w j + 1 ∧
    min (max A (w i)) B - w j ≤ min A (max (w j) B) - w i + 1
  have := step i j hij
  omega

private theorem depth_interval {n : ℕ} (w : Fin n → ℕ)
    (step : ∀ i j : Fin n, j.val = i.val + 1 → w j ≤ w i + 1 ∧ w i ≤ w j + 1)
    (i j : Fin n) (hij : i ≤ j) :
    let d := fun k : Fin n =>
      min ((Finset.univ.filter (· < k)).sup w) ((Finset.univ.filter (k < ·)).sup w) - w k
    d i ≤ d j + (j.val - i.val) ∧ d j ≤ d i + (j.val - i.val) := by
  let d := fun k : Fin n =>
    min ((Finset.univ.filter (· < k)).sup w) ((Finset.univ.filter (k < ·)).sup w) - w k
  change d i ≤ d j + (j.val - i.val) ∧ d j ≤ d i + (j.val - i.val)
  have key : ∀ a (ha : a < n), i.val ≤ a →
      d i ≤ d ⟨a, ha⟩ + (a - i.val) ∧ d ⟨a, ha⟩ ≤ d i + (a - i.val) := by
    intro a
    induction a with
    | zero =>
      intro ha hia
      have e : (⟨0, ha⟩ : Fin n) = i := Fin.ext (by change 0 = i.val; omega)
      simp [e]
    | succ a ih =>
      intro ha hia
      by_cases e : i.val = a + 1
      · have e' : (⟨a + 1, ha⟩ : Fin n) = i := Fin.ext e.symm
        simp [e', e]
      · have h := ih (by omega) (by omega)
        have h' := depth_adjacent w step ⟨a, by omega⟩ ⟨a + 1, ha⟩ rfl
        change d ⟨a, _⟩ ≤ d ⟨a + 1, _⟩ + 1 ∧ d ⟨a + 1, _⟩ ≤ d ⟨a, _⟩ + 1 at h'
        omega
  exact key j.val j.isLt hij

private theorem smooth_records {n D : ℕ} (w : Fin n → ℕ) (hw : w ∈ smoothWords n)
    (p : Fin n) (hp : D + 1 ≤ w p) :
    let d := fun k : Fin n =>
      min ((Finset.univ.filter (· < k)).sup w) ((Finset.univ.filter (k < ·)).sup w) - w k
    ∃ f : Fin (D + 1) → Fin n, Function.Injective f ∧
      (∀ k, f k ≤ p ∧ w (f k) = k.val + 1 ∧ d (f k) = 0) ∧
      (∀ k, f k ≤ f (Fin.last D)) := by
  classical
  obtain ⟨_, hzero, hstep⟩ := (mem_smoothWords_iff w).mp hw
  let d := fun k : Fin n =>
    min ((Finset.univ.filter (· < k)).sup w) ((Finset.univ.filter (k < ·)).sup w) - w k
  have hex (k : Fin (D + 1)) : ∃ a : ℕ, ∃ ha : a < n, k.val + 1 ≤ w ⟨a, ha⟩ :=
    ⟨p.val, p.isLt, by change k.val + 1 ≤ w p; have := k.isLt; omega⟩
  let f (k : Fin (D + 1)) : Fin n := ⟨Nat.find (hex k), (Nat.find_spec (hex k)).1⟩
  have hupper (k : Fin (D + 1)) : f k ≤ p :=
    Nat.find_min' (hex k) ⟨p.isLt, by change k.val + 1 ≤ w p; have := k.isLt; omega⟩
  have hvalue (k : Fin (D + 1)) : w (f k) = k.val + 1 := by
    have hge : k.val + 1 ≤ w (f k) := (Nat.find_spec (hex k)).2
    by_cases hz : (f k).val = 0
    · have := hzero (f k) hz
      omega
    · let prev : Fin n := ⟨(f k).val - 1, by have := (f k).isLt; omega⟩
      have hlt : w prev < k.val + 1 := by
        by_contra! h
        have := Nat.find_min' (hex k) ⟨prev.isLt, h⟩
        change (f k).val ≤ (f k).val - 1 at this
        omega
      have hs := (hstep prev (f k) (by dsimp [prev]; omega)).1
      omega
  have hdepth (k : Fin (D + 1)) : d (f k) = 0 := by
    apply Nat.sub_eq_zero_of_le
    apply (min_le_left _ _).trans
    apply Finset.sup_le
    intro a ha
    have hlt : a < f k := (Finset.mem_filter.mp ha).2
    have hsmall : w a < k.val + 1 := by
      by_contra! h
      have := Nat.find_min' (hex k) ⟨a.isLt, h⟩
      change (f k).val ≤ a.val at this
      omega
    rw [hvalue]
    omega
  refine ⟨f, ?_, fun k => ⟨hupper k, hvalue k, hdepth k⟩, ?_⟩
  · intro a b e
    apply Fin.ext
    have h := congrArg w e
    rw [hvalue a, hvalue b] at h
    omega
  · intro k
    apply Nat.find_min'
    refine ⟨(f (Fin.last D)).isLt, ?_⟩
    rw [hvalue]
    have := k.isLt
    simp only [Fin.val_last]
    omega

private theorem smooth_depth_budget {n : ℕ} (w : Fin n → ℕ) (hw : w ∈ smoothWords n) :
    ∃ D : ℕ, wordCapacity w + 2 * D ^ 2 + D ≤ n * D := by
  classical
  let d := fun k : Fin n =>
    min ((Finset.univ.filter (· < k)).sup w) ((Finset.univ.filter (k < ·)).sup w) - w k
  let D := Finset.univ.sup d
  have hD (j : Fin n) : d j ≤ D := Finset.le_sup (Finset.mem_univ j)
  refine ⟨D, ?_⟩
  by_cases hzero : D = 0
  · have hc : wordCapacity w = 0 := Finset.sum_eq_zero fun j _ =>
      Nat.eq_zero_of_le_zero (by simpa only [hzero] using hD j)
    simp [hzero, hc]
  have hpos : 0 < D := Nat.pos_of_ne_zero hzero
  obtain ⟨a, ha, _⟩ := Finset.lt_sup_iff.mp hpos
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup _ ⟨a, ha⟩ d
  have hdi : d i = D := hi.symm
  obtain ⟨hpositive, _, hstep⟩ := (mem_smoothWords_iff w).mp hw
  have hbefore : D < (Finset.univ.filter (· < i)).sup w := by
    have hp := hpositive i
    dsimp [d] at hdi
    omega
  obtain ⟨p, hp, hpw⟩ := Finset.lt_sup_iff.mp hbefore
  have hpi : p < i := (Finset.mem_filter.mp hp).2
  obtain ⟨f, hinj, hf, hfl⟩ := smooth_records w hw p (by omega : D + 1 ≤ w p)
  let l := f (Fin.last D)
  have hl : l < i := (hf (Fin.last D)).1.trans_lt hpi
  have hzl : d l = 0 := (hf (Fin.last D)).2.2
  have hdist := depth_interval w hstep l i hl.le
  change d l ≤ d i + (i.val - l.val) ∧ d i ≤ d l + (i.val - l.val) at hdist
  have hli : l.val + D ≤ i.val := by omega
  let last : Fin n := ⟨n - 1, by have := i.isLt; omega⟩
  have hzlast : d last = 0 := by
    have he : Finset.univ.filter (last < ·) = (∅ : Finset (Fin n)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have := k.isLt
      change ¬ n - 1 < k.val
      omega
    simp [d, he]
  have hilast : i ≤ last := by change i.val ≤ n - 1; have := i.isLt; omega
  have hdistlast := depth_interval w hstep i last hilast
  change d i ≤ d last + (n - 1 - i.val) ∧ d last ≤ d i + (n - 1 - i.val) at hdistlast
  have hir : i.val + D < n := by omega
  let middle (k : Fin (D - 1)) : Fin n :=
    ⟨l.val + D - 1 - k.val, by have := k.isLt; have := i.isLt; omega⟩
  let right (k : Fin D) : Fin n := ⟨n - D + k.val, by have := k.isLt; omega⟩
  have hmid (k : Fin (D - 1)) : l < middle k ∧ middle k < i := by
    have := k.isLt
    change l.val < l.val + D - 1 - k.val ∧ l.val + D - 1 - k.val < i.val
    omega
  have hright (k : Fin D) : i < right k := by change i.val < n - D + k.val; omega
  have hminj : Function.Injective middle := by
    intro a b h
    apply Fin.ext
    have he := congrArg Fin.val h
    change l.val + D - 1 - a.val = l.val + D - 1 - b.val at he
    have := a.isLt
    have := b.isLt
    omega
  have hrinj : Function.Injective right := by
    intro a b h
    apply Fin.ext
    have he := congrArg Fin.val h
    change n - D + a.val = n - D + b.val at he
    omega
  let L := Finset.univ.image f
  let M := Finset.univ.image middle
  let R := Finset.univ.image right
  have hLM : Disjoint L M := Finset.disjoint_left.mpr fun j hj hj' => by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨b, _, e⟩ := Finset.mem_image.mp hj'
    have h := hfl a
    have h' := (hmid b).1
    rw [e] at h'
    omega
  have hLR : Disjoint L R := Finset.disjoint_left.mpr fun j hj hj' => by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨b, _, e⟩ := Finset.mem_image.mp hj'
    have h := (hf a).1.trans_lt hpi
    have h' := hright b
    rw [e] at h'
    omega
  have hMR : Disjoint M R := Finset.disjoint_left.mpr fun j hj hj' => by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨b, _, e⟩ := Finset.mem_image.mp hj'
    have h := (hmid a).2
    have h' := hright b
    rw [e] at h'
    omega
  let deficit (j : Fin n) := D - d j
  have hLsum : ∑ j ∈ L, deficit j = (D + 1) * D := by
    dsimp only [L]
    rw [Finset.sum_image hinj.injOn]
    have hfzero : ∀ k, d (f k) = 0 := fun k => (hf k).2.2
    simp [deficit, hfzero]
  have hMsum : (∑ k : Fin (D - 1), (k.val + 1)) ≤ ∑ j ∈ M, deficit j := by
    dsimp only [M]
    rw [Finset.sum_image hminj.injOn]
    apply Finset.sum_le_sum
    intro k _
    have h := depth_interval w hstep l (middle k) (hmid k).1.le
    change d l ≤ d (middle k) + ((middle k).val - l.val) ∧
      d (middle k) ≤ d l + ((middle k).val - l.val) at h
    have hk := k.isLt
    change d l ≤ d (middle k) + (l.val + D - 1 - k.val - l.val) ∧
      d (middle k) ≤ d l + (l.val + D - 1 - k.val - l.val) at h
    change k.val + 1 ≤ D - d (middle k)
    omega
  have hRsum : (∑ k : Fin D, (k.val + 1)) ≤ ∑ j ∈ R, deficit j := by
    dsimp only [R]
    rw [Finset.sum_image hrinj.injOn]
    apply Finset.sum_le_sum
    intro k _
    have hle : right k ≤ last := by have := (right k).isLt; change (right k).val ≤ n - 1; omega
    have h := depth_interval w hstep (right k) last hle
    change d (right k) ≤ d last + (last.val - (right k).val) ∧
      d last ≤ d (right k) + (last.val - (right k).val) at h
    have hk := k.isLt
    change d (right k) ≤ d last + (n - 1 - (n - D + k.val)) ∧
      d last ≤ d (right k) + (n - 1 - (n - D + k.val)) at h
    change k.val + 1 ≤ D - d (right k)
    omega
  have hsum : (D + 1) * D + (∑ k : Fin (D - 1), (k.val + 1)) +
      (∑ k : Fin D, (k.val + 1)) ≤ ∑ j : Fin n, deficit j := by
    calc
      _ ≤ (∑ j ∈ L, deficit j) + (∑ j ∈ M, deficit j) + ∑ j ∈ R, deficit j := by omega
      _ = ∑ j ∈ (L ∪ M) ∪ R, deficit j := by
        rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hLR, hMR⟩), Finset.sum_union hLM]
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hcap : wordCapacity w + ∑ j : Fin n, deficit j = n * D := by
    unfold wordCapacity
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : Fin n, D := Finset.sum_congr rfl fun j _ => Nat.add_sub_of_le (hD j)
      _ = _ := by simp
  have htri (a : ℕ) : 2 * (∑ k : Fin a, (k.val + 1)) = a * (a + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => k + 1) a]
    have h := Finset.sum_range_id_mul_two (a + 1)
    rw [Finset.sum_range_succ'] at h
    simpa [Nat.mul_comm] using h
  have hm := htri (D - 1)
  have hr := htri D
  have hd : D - 1 + 1 = D := by omega
  rw [hd] at hm
  nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ D)]

private theorem smooth_capacity_bound (m p : ℕ) (hm : 1 ≤ m) (hp : p ≤ 3)
    (w : Fin (4 * m + p) → ℕ) (hw : w ∈ smoothWords (4 * m + p)) :
    wordCapacity w ≤ m * (2 * m + p - 1) := by
  obtain ⟨D, hD⟩ := smooth_depth_budget w hw
  have ht : 2 * m + p - 1 + 1 = 2 * m + p := by omega
  have hcast : ((2 * m + p - 1 : ℕ) : ℤ) = 2 * (m : ℤ) + p - 1 := by omega
  have hb : (wordCapacity w : ℤ) + 2 * (D : ℤ) ^ 2 + D ≤ (4 * (m : ℤ) + p) * D := by
    exact_mod_cast hD
  have hgoal : (wordCapacity w : ℤ) ≤ (m : ℤ) * (2 * m + p - 1) := by
    by_cases he : D = m
    · subst D
      nlinarith
    · by_cases hle : D < m
      · have hnonneg : 0 ≤ ((m : ℤ) - D) * (2 * ((m : ℤ) - D) + p - 1) :=
          mul_nonneg (by omega) (by omega)
        nlinarith
      · have hnonneg : 0 ≤ ((D : ℤ) - m) * (2 * ((D : ℤ) - m) - p + 1) :=
          mul_nonneg (by omega) (by omega)
        nlinarith
  exact_mod_cast (by simpa only [hcast] using hgoal :
    (wordCapacity w : ℤ) ≤ (m : ℤ) * ((2 * m + p - 1 : ℕ) : ℤ))

private def basin (m p : ℕ) (i : Fin (4 * m + p)) : ℕ :=
  if i.val ≤ m then i.val + 1
  else if i.val < 2 * m then 2 * m + 1 - i.val
  else if i.val < 3 * m + p then 1
  else i.val + 2 - (3 * m + p)

private theorem basin_mem (m p : ℕ) (hm : 1 ≤ m) : basin m p ∈ smoothWords (4 * m + p) := by
  apply (mem_smoothWords_iff _).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have := i.isLt
    unfold basin
    split_ifs <;> omega
  · intro i hi
    simp [basin, hi]
  · intro i j hij
    have := i.isLt
    have := j.isLt
    unfold basin
    split_ifs <;> omega

private theorem basin_depth (m p : ℕ) (hm : 1 ≤ m) (i : Fin (4 * m + p)) :
    min ((Finset.univ.filter (· < i)).sup (basin m p))
      ((Finset.univ.filter (i < ·)).sup (basin m p)) - basin m p i =
    if i.val ≤ m then 0 else if i.val < 2 * m then i.val - m
    else if i.val < 3 * m + p then m else 4 * m + p - 1 - i.val := by
  have hb (j : Fin (4 * m + p)) : basin m p j ≤ m + 1 := by
    have := j.isLt
    unfold basin
    split_ifs <;> omega
  by_cases hi : i.val ≤ m
  · have hleft : (Finset.univ.filter (· < i)).sup (basin m p) ≤ basin m p i := by
      apply Finset.sup_le
      intro j hj
      have hji := (Finset.mem_filter.mp hj).2
      have hjm : j.val ≤ m := by omega
      simp only [basin, ite_eq_left hi, ite_eq_left hjm]
      omega
    rw [ite_eq_left hi, Nat.sub_eq_zero_of_le ((min_le_left _ _).trans hleft)]
  · let peak : Fin (4 * m + p) := ⟨m, by omega⟩
    let last : Fin (4 * m + p) := ⟨4 * m + p - 1, by omega⟩
    have hpeak : basin m p peak = m + 1 := by simp [basin, peak]
    have hlast : basin m p last = m + 1 := by
      have hl : ¬ (4 * m + p - 1) ≤ m := by omega
      have hl' : ¬ (4 * m + p - 1) < 2 * m := by omega
      have hl'' : ¬ (4 * m + p - 1) < 3 * m + p := by omega
      simp only [basin, last, ite_eq_right hl, ite_eq_right hl', ite_eq_right hl'']
      omega
    have hleft : (Finset.univ.filter (· < i)).sup (basin m p) = m + 1 := by
      apply le_antisymm (Finset.sup_le fun j _ => hb j)
      rw [← hpeak]
      exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ peak, by change m < i.val; omega⟩)
    by_cases hilast : i = last
    · have he : Finset.univ.filter (last < ·) = (∅ : Finset (Fin (4 * m + p))) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        change ¬ 4 * m + p - 1 < j.val
        have := j.isLt
        omega
      simp only [hilast, he, Finset.sup_empty]
      dsimp [last]
      split_ifs <;> omega
    · have hright : (Finset.univ.filter (i < ·)).sup (basin m p) = m + 1 := by
        apply le_antisymm (Finset.sup_le fun j _ => hb j)
        rw [← hlast]
        apply Finset.le_sup
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ last, ?_⟩
        have hn := i.isLt
        have hne : i.val ≠ 4 * m + p - 1 := by intro e; apply hilast; exact Fin.ext e
        change i.val < 4 * m + p - 1
        omega
      rw [hleft, hright, min_self, ite_eq_right hi]
      unfold basin
      rw [ite_eq_right hi]
      split_ifs <;> omega

private theorem basin_capacity (m p : ℕ) (hm : 1 ≤ m) :
    wordCapacity (basin m p) = m * (2 * m + p - 1) := by
  let F (i : ℕ) := if i ≤ m then 0 else if i < 2 * m then i - m
    else if i < 3 * m + p then m else 4 * m + p - 1 - i
  have hd (i : Fin (4 * m + p)) :
      min ((Finset.univ.filter (· < i)).sup (basin m p))
        ((Finset.univ.filter (i < ·)).sup (basin m p)) - basin m p i = F i.val :=
    basin_depth m p hm i
  unfold wordCapacity
  simp_rw [hd]
  rw [Fin.sum_univ_eq_sum_range F (4 * m + p)]
  have hfirst : ∑ k ∈ Finset.range (m + 1), F k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have := Finset.mem_range.mp hk
    simp only [F, ite_eq_left (by omega : k ≤ m)]
  have hdesc : ∑ k ∈ Finset.range (m - 1), F (m + 1 + k) =
      ∑ k ∈ Finset.range (m - 1), (k + 1) := by
    apply Finset.sum_congr rfl
    intro k hk
    have := Finset.mem_range.mp hk
    dsimp [F]
    split_ifs <;> omega
  have hbottom : ∑ k ∈ Finset.range (m + p), F (m + 1 + (m - 1) + k) = (m + p) * m := by
    calc
      _ = ∑ _ ∈ Finset.range (m + p), m := by
        apply Finset.sum_congr rfl
        intro k hk
        have := Finset.mem_range.mp hk
        dsimp [F]
        split_ifs <;> omega
      _ = _ := by simp
  have hasc : ∑ k ∈ Finset.range m, F (m + 1 + (m - 1) + (m + p) + k) =
      ∑ k ∈ Finset.range m, (m - 1 - k) := by
    apply Finset.sum_congr rfl
    intro k hk
    have := Finset.mem_range.mp hk
    dsimp [F]
    split_ifs <;> omega
  rw [show 4 * m + p = m + 1 + (m - 1) + (m + p) + m by omega,
    Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add,
    hfirst, hdesc, hbottom, hasc, zero_add]
  have hreflect : ∑ k ∈ Finset.range m, (m - 1 - k) = ∑ k ∈ Finset.range m, k :=
    Finset.sum_range_reflect (fun k : ℕ => k) m
  rw [hreflect]
  have hsucc : (∑ k ∈ Finset.range (m - 1), (k + 1)) = ∑ k ∈ Finset.range m, k := by
    have h := Finset.sum_range_succ' (fun k : ℕ => k) (m - 1)
    have he : m - 1 + 1 = m := by omega
    rw [he] at h
    simpa using h.symm
  rw [hsucc]
  have hs := Finset.sum_range_id_mul_two m
  have ht : 2 * m + p - 1 = (m - 1) + (m + p) := by omega
  rw [ht, Nat.mul_add]
  nlinarith

/-- **Maximum capacity of smooth words.** A smooth word is a word of positive integers with first
letter $1$ whose consecutive letters differ by at most $1$. Let
$r(n; q) = \sum_w q^{\mathrm{cap}(w)}$, summed over the smooth words $w$ of length $n$, where
$\mathrm{cap}(w)$ is the capacity of $w$. For all $m \ge 1$ and $0 \le p \le 3$, the degree of
$r(4m + p; q)$ in $q$ is $m(2m + p - 1)$. Since $r(n; q)$ is a nonzero polynomial with
nonnegative coefficients, this degree is the maximum capacity of a smooth word of length
$4m + p$ (Mansour and Shattuck's Theorem 5).

Source: Toufik Mansour and Mark Shattuck, *Enumeration of Catalan and Smooth Words According
to Capacity*, INTEGERS 25 (2025), Article A5, Theorem 5 (`integers-2025-A5-thm-5`). -/
public theorem smoothWords_capacity_natDegree (m p : ℕ) (hm : 1 ≤ m) (hp : p ≤ 3) :
    (capacityDist (smoothWords (4 * m + p))).natDegree = m * (2 * m + p - 1)
    := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [capacityDist, Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro w hw
    have h := smooth_capacity_bound m p hm hp w hw
    rw [Polynomial.coeff_X_pow]
    split <;> omega
  · apply ne_of_gt
    rw [capacityDist, Polynomial.finsetSum_coeff]
    apply Finset.sum_pos'
    · intro w _
      rw [Polynomial.coeff_X_pow]
      split <;> norm_num
    · refine ⟨basin m p, basin_mem m p hm, ?_⟩
      rw [Polynomial.coeff_X_pow, basin_capacity m p hm]
      norm_num

end MetaMathlibExt
