/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Instances.Real.Lemmas
public import MathlibExt.Combinatorics.Sequences.ThrowbackSequences
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Count
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Frequencies of leaders in throwback sequences

Every value in an injective sequence of positive integers has a nonzero limiting frequency
among the leaders. For a fixed value, we show that its leader times are eventually periodic.
The exact frequencies follow by counting the changes in rank among leaders at or above a
fixed value. The bounded rank correction vanishes in the limit.
-/

namespace MetaMathlibExt

namespace throwbackSequence_limiting_frequency_ne_zero

open Filter

private abbrev row (X : ℕ → ℕ) (t : ℕ) : ℕ → ℕ := (throwback id)^[t] X

private theorem step (X : ℕ → ℕ) (t i : ℕ) :
    row X (t + 1) i =
      if i < row X t 0 then row X t (i + 1) else if i = row X t 0 then row X t 0 else
        row X t i := by
  simp only [row, Function.iterate_succ_apply', throwback, id_eq]

private theorem row_injective {X : ℕ → ℕ} (hinj : Function.Injective X) (t : ℕ) :
    Function.Injective (row X t) := by
  induction t with
  | zero => exact hinj
  | succ t ih =>
    intro i j h
    simp only [step] at h
    split_ifs at h <;> have := ih h <;> omega

private theorem row_pos {X : ℕ → ℕ} (hX : ∀ i, 0 < X i) (t i : ℕ) : 0 < row X t i := by
  induction t generalizing i with
  | zero => exact hX i
  | succ t ih => rw [step]; split_ifs <;> apply ih

/-- Among the first `p` distinct positive entries, at least one has value at least `p`. -/
private theorem large_entry {s : ℕ → ℕ} (hs : ∀ i, 0 < s i) (hinj : Function.Injective s)
    (p : ℕ) (hp : 0 < p) : ∃ i < p, p ≤ s i := by
  by_contra! h
  let f (i : Fin p) : Fin (p - 1) := ⟨s i - 1, by
    have := h i i.isLt
    have := hs i
    omega⟩
  have hf : Function.Injective f := by
    intro i j hij
    have hv : s i - 1 = s j - 1 := congrArg Fin.val hij
    have := hs i
    have := hs j
    exact Fin.ext (hinj (by omega))
  have := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at this
  omega

/-- Every entry reaches the front when enough throwbacks have been performed. -/
private theorem reaches {X : ℕ → ℕ} (hX : ∀ i, 0 < X i) (hinj : Function.Injective X)
    (p t : ℕ) : ∃ k ≥ t, row X k 0 = row X t p := by
  classical
  induction p using Nat.strong_induction_on generalizing t with
  | ind p ih =>
    rcases p with _ | p
    · exact ⟨t, le_rfl, rfl⟩
    obtain ⟨i, hi, hv⟩ := large_entry (row_pos hX t) (row_injective hinj t) (p + 1) (by omega)
    obtain ⟨k, hk, he⟩ := ih i hi t
    have hex : ∃ d, p + 1 ≤ row X (t + d) 0 := ⟨k - t, by rwa [Nat.add_sub_of_le hk, he]⟩
    -- Until the first leader of value at least `p + 1`, the entry at that position stays put.
    let d := Nat.find hex
    have fixed (e : ℕ) (hle : e ≤ d) : row X (t + e) (p + 1) = row X t (p + 1) := by
      induction e with
      | zero => rfl
      | succ e he =>
        have hsmall : ¬ p + 1 ≤ row X (t + e) 0 := Nat.find_min hex (by omega : e < d)
        rw [← Nat.add_assoc, step, ite_eq_right (by omega), ite_eq_right (by omega)]
        exact he (by omega)
    have hlarge : p + 1 ≤ row X (t + d) 0 := Nat.find_spec hex
    obtain ⟨l, hl, heq⟩ := ih p (by omega) (t + d + 1)
    exact ⟨l, by omega, heq.trans (by rw [step, ite_eq_left (by omega), fixed d le_rfl])⟩

/-- Once a value at most `b` is within the first `b + 1` positions, it stays there. -/
private theorem stays {X : ℕ → ℕ} {v b t : ℕ} (hv : v ≤ b)
    (h : ∃ i ≤ b, row X t i = v) (k : ℕ) (hk : t ≤ k) : ∃ i ≤ b, row X k i = v := by
  induction k, hk using Nat.le_induction with
  | base => exact h
  | succ k hk ih =>
    obtain ⟨i, hi, he⟩ := ih
    cases i with
    | zero => exact ⟨v, hv, by simp [step, he]⟩
    | succ i =>
      by_cases hl : i < row X k 0
      · exact ⟨i, by omega, by rwa [step, ite_eq_left hl]⟩
      · exact ⟨i + 1, hi, by rwa [step, ite_eq_right (by omega), ite_eq_right (by omega)]⟩

/-- On a tail, every entry of value at most `b` is among the first `b + 1` positions. -/
private theorem clean_tail {X : ℕ → ℕ} (hX : ∀ i, 0 < X i) (hinj : Function.Injective X)
    (b : ℕ) : ∀ᶠ t in atTop, ∀ i, b < i → b < row X t i := by
  classical
  have clean (v : Fin (b + 1)) : ∀ᶠ t in atTop, ∀ i, row X t i = v → i ≤ b := by
    by_cases h : ∃ t i, row X t i = v
    · obtain ⟨t, i, hit⟩ := h
      obtain ⟨k, _, hk⟩ := reaches hX hinj i t
      filter_upwards [eventually_ge_atTop k] with l hl
      obtain ⟨q, hq, he⟩ := stays (Nat.le_of_lt_succ v.isLt)
        ⟨0, Nat.zero_le _, hk.trans hit⟩ l hl
      intro j hj
      rwa [row_injective hinj l (hj.trans he.symm)]
    · exact Eventually.of_forall fun t i hi => (h ⟨t, i, hi⟩).elim
  filter_upwards [eventually_all.mpr clean] with t ht i hi
  by_contra! h
  exact hi.not_ge (ht ⟨row X t i, by omega⟩ i rfl)

/-- After the small values have entered the prefix, its entries with all larger values
identified form a finite deterministic system. -/
private theorem periodic_hits {X : ℕ → ℕ} (hX : ∀ i, 0 < X i) (hinj : Function.Injective X)
    (j : ℕ) : ∃ a d, 0 < d ∧ row X a 0 = X j ∧
      ∀ n ≥ a, row X (n + d) 0 = X j ↔ row X n 0 = X j := by
  let b := X j
  obtain ⟨K, hK⟩ := eventually_atTop.mp (clean_tail hX hinj b)
  let clip (t i : ℕ) := min (row X t i) (b + 1)
  let state (t : ℕ) (i : Fin (b + 1)) : Fin (b + 2) :=
    ⟨clip t i, by dsimp [clip]; omega⟩
  have next {t u : ℕ} (ht : K ≤ t) (hu : K ≤ u) (he : state t = state u) :
      state (t + 1) = state (u + 1) := by
    have eqv (i : ℕ) : clip t i = clip u i := by
      by_cases hi : i ≤ b
      · exact congrArg Fin.val (congrFun he ⟨i, by omega⟩)
      · have := hK t ht i (by omega)
        have := hK u hu i (by omega)
        dsimp [clip]
        omega
    have head := eqv 0
    dsimp [clip] at head
    funext i
    apply Fin.ext
    change min (row X (t + 1) i) (b + 1) = min (row X (u + 1) i) (b + 1)
    rw [step, step]
    have hi := i.isLt
    by_cases h : (i : ℕ) < row X t 0
    · rw [ite_eq_left h, ite_eq_left (by omega)]
      exact eqv (i + 1 : ℕ)
    · rw [ite_eq_right h, ite_eq_right (by omega : ¬ (i : ℕ) < row X u 0)]
      by_cases h' : (i : ℕ) = row X t 0
      · rw [ite_eq_left h', ite_eq_left (by omega)]
        exact head
      · rw [ite_eq_right h', ite_eq_right (by omega)]
        exact eqv i
  obtain ⟨k, _, hk⟩ := reaches hX hinj j 0
  obtain ⟨t, ht, u, _, htu, heq⟩ := (Set.Ici_infinite (max K k)).exists_lt_map_eq_of_mapsTo
    (f := state) (fun _ _ => Set.mem_univ _) Set.finite_univ
  change max K k ≤ t at ht
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htu.le
  have repeats (n : ℕ) (hn : t ≤ n) : state n = state (n + d) := by
    induction n, hn using Nat.le_induction with
    | base => exact heq
    | succ n hn ih =>
      rw [Nat.add_right_comm n 1 d]
      exact next (by omega) (by omega) ih
  obtain ⟨q, _, hq⟩ := stays (le_refl b) ⟨0, Nat.zero_le _, hk⟩ t (by omega)
  obtain ⟨a, ha, hit⟩ := reaches hX hinj q t
  refine ⟨a, d, by omega, hit.trans hq, fun n hn => ?_⟩
  have eqhead : clip n 0 = clip (n + d) 0 :=
    congrArg Fin.val (congrFun (repeats n (by omega)) ⟨0, by omega⟩)
  change row X (n + d) 0 = b ↔ row X n 0 = b
  dsimp [clip] at eqhead
  omega

/-- Subtracting the mean count per period leaves a bounded error in every prefix count. -/
private theorem frequency_of_period {P : ℕ → Prop} [DecidablePred P] {a d : ℕ}
    (hd : 0 < d) (ha : P a) (period : ∀ n ≥ a, P (n + d) ↔ P n) :
    ∃ c : ℝ, c ≠ 0 ∧ Tendsto (fun n : ℕ => (Nat.count P n : ℝ) / n) atTop (nhds c) := by
  let hits := Nat.count P (a + d) - Nat.count P a
  have hlt := Nat.count_strict_mono ha (by omega : a < a + d)
  have hpos : 0 < hits := Nat.sub_pos_of_lt hlt
  have block (n : ℕ) (hn : a ≤ n) : Nat.count P (n + d) = Nat.count P n + hits := by
    induction n, hn using Nat.le_induction with
    | base => dsimp [hits]; omega
    | succ n hn ih =>
      rw [Nat.add_right_comm n 1 d, Nat.count_succ, ih, Nat.count_succ P n]
      simp only [period n hn, Nat.add_right_comm]
  let c : ℝ := hits / (d : ℝ)
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hmean : c * d = hits := div_mul_cancel₀ _ hd'
  let err (n : ℕ) : ℝ := Nat.count P n - c * n
  have rep (n : ℕ) (hn : a ≤ n) : err (n + d) = err n := by
    simp only [err, block n hn, Nat.cast_add, mul_add, hmean]
    ring
  have finite_err : (Set.range err).Finite := by
    apply ((Finset.range (a + d)).finite_toSet.image err).subset
    rintro _ ⟨n, rfl⟩
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n < a + d
      · exact ⟨n, Finset.mem_range.mpr hn, rfl⟩
      · have he := rep (n - d) (by omega)
        rw [Nat.sub_add_cancel (by omega : d ≤ n)] at he
        rw [he]
        exact ih (n - d) (by omega)
  obtain ⟨lo, hlo⟩ := finite_err.bddBelow
  obtain ⟨hi, hhi⟩ := finite_err.bddAbove
  have hzero : Tendsto (fun n : ℕ => err n / n) atTop (nhds 0) :=
    tendsto_bdd_div_atTop_nhds_zero (.of_forall fun n => hlo (Set.mem_range_self n))
      (.of_forall fun n => hhi (Set.mem_range_self n)) tendsto_natCast_atTop_atTop
  refine ⟨c, div_ne_zero (by exact_mod_cast hpos.ne') hd', ?_⟩
  apply (show Tendsto (fun n : ℕ => err n / n + c) atTop (nhds c) by
    simpa using hzero.add_const c).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [err, sub_div, mul_div_cancel_right₀ _ hn']

-- The old leader is reinserted at its value, so a throwback permutes the row.
private theorem row_range (X : ℕ → ℕ) (t : ℕ) : Set.range (row X t) = Set.range X := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← ih]
    ext x
    constructor
    · rintro ⟨i, hi⟩
      rw [step] at hi
      split_ifs at hi <;> exact ⟨_, hi⟩
    · rintro ⟨i, rfl⟩
      cases i with
      | zero => exact ⟨row X t 0, by simp [step]⟩
      | succ i =>
        by_cases hi : i < row X t 0
        · exact ⟨i, by rw [step, ite_eq_left hi]⟩
        · exact ⟨i + 1, by rw [step, ite_eq_right (by omega), ite_eq_right (by omega)]⟩

private noncomputable def position {X : ℕ → ℕ} {x : ℕ} (hx : x ∈ Set.range X) (t : ℕ) : ℕ := by
  classical
  have h : x ∈ Set.range (row X t) := by rwa [row_range]
  exact Nat.find (p := fun i => row X t i = x) h

private theorem position_value {X : ℕ → ℕ} {x : ℕ} (hx : x ∈ Set.range X) (t : ℕ) :
    row X t (position hx t) = x := by
  classical
  unfold position
  exact Nat.find_spec (p := fun i => row X t i = x) _

private theorem position_eq {X : ℕ → ℕ} {x : ℕ} (hinj : Function.Injective X)
    (hx : x ∈ Set.range X) {t i : ℕ} (hi : row X t i = x) : position hx t = i :=
  row_injective hinj t ((position_value hx t).trans hi.symm)

private theorem count_congr_below {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (n : ℕ) (h : ∀ i < n, P i ↔ Q i) : Nat.count P n = Nat.count Q n :=
  le_antisymm (Nat.count_mono_left fun i hi => (h i hi).1)
    (Nat.count_mono_left fun i hi => (h i hi).2)

-- If the leader is inserted after the position being tracked, the earlier
-- positions shift left and the count loses exactly the old leader's indicator.
private theorem count_shift_prefix (X : ℕ → ℕ) (t p : ℕ) (hp : 0 < p)
    (hy : p ≤ row X t 0) (P : ℕ → Prop) [DecidablePred P] :
    Nat.count (fun i => P (row X (t + 1) i)) (p - 1) + (if P (row X t 0) then 1 else 0) =
      Nat.count (fun i => P (row X t i)) p := by
  have hs : Nat.count (fun i => P (row X (t + 1) i)) (p - 1) =
      Nat.count (fun i => P (row X t (i + 1))) (p - 1) :=
    count_congr_below _ fun i hi => by rw [step, ite_eq_left (by omega)]
  rw [hs, ← Nat.count_succ' (fun i => P (row X t i)), Nat.sub_add_cancel (by omega)]

-- If the leader is reinserted before the tracked position, the earlier values
-- have only been permuted. The first y+1 positions rotate, and the rest stay put.
private theorem count_rotation_prefix (X : ℕ → ℕ) (t p : ℕ)
    (hy : row X t 0 < p) (P : ℕ → Prop) [DecidablePred P] :
    Nat.count (fun i => P (row X (t + 1) i)) p = Nat.count (fun i => P (row X t i)) p := by
  let y := row X t 0
  have hs : Nat.count (fun i => P (row X (t + 1) i)) y =
      Nat.count (fun i => P (row X t (i + 1))) y :=
    count_congr_below _ fun i hi => by rw [step, ite_eq_left hi]
  have h0 : row X (t + 1) y = y := by simp [step, y]
  have hblock : Nat.count (fun i => P (row X (t + 1) i)) (y + 1) =
      Nat.count (fun i => P (row X t i)) (y + 1) := by
    rw [Nat.count_succ, hs, h0, Nat.count_succ']
  have hsplit : p = (y + 1) + (p - (y + 1)) := by dsimp only [y]; omega
  rw [hsplit, Nat.count_add (fun i => P (row X (t + 1) i)) (y + 1),
    Nat.count_add (fun i => P (row X t i)) (y + 1), hblock]
  congr 1
  apply count_congr_below
  intro i _
  rw [step, ite_eq_right (by dsimp [y]; omega), ite_eq_right (by dsimp [y]; omega)]

open Classical in
private noncomputable def smaller (X : ℕ → ℕ) (x : ℕ) : Finset ℕ :=
  (Finset.range x).filter fun v => v ∈ Set.range X

private theorem smaller_mem {X : ℕ → ℕ} {x v : ℕ} :
    v ∈ smaller X x ↔ v < x ∧ v ∈ Set.range X := by
  classical
  simp [smaller]

private theorem smaller_le (X : ℕ → ℕ) (x : ℕ) : (smaller X x).card ≤ x := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

private theorem smaller_ncard (X : ℕ → ℕ) (hinj : Function.Injective X) (x : ℕ) :
    (smaller X x).card = Set.ncard {i | X i < x} := by
  have h : (↑(smaller X x) : Set ℕ) = X '' {i | X i < x} := by
    ext v
    rw [Finset.mem_coe, smaller_mem]
    constructor
    · rintro ⟨hv, ⟨i, rfl⟩⟩
      exact ⟨i, hv, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, ⟨i, rfl⟩⟩
  rw [← Set.ncard_coe_finset, h, Set.ncard_image_of_injective _ hinj]

private theorem count_small_value {X : ℕ → ℕ} (hinj : Function.Injective X) {x t : ℕ}
    (hc : ∀ i, x ≤ i → x ≤ row X t i) :
    Nat.count (fun i => row X t i < x) x = (smaller X x).card := by
  classical
  let J := (Finset.range x).filter fun i => row X t i < x
  have h : J.image (row X t) = smaller X x := by
    ext v
    rw [Finset.mem_image, smaller_mem]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(Finset.mem_filter.mp hi).2, row_range X t ▸ ⟨i, rfl⟩⟩
    · rintro ⟨hv, hs⟩
      have hv' : v ∈ Set.range (row X t) := (row_range X t).symm ▸ hs
      obtain ⟨i, rfl⟩ := hv'
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
        by_contra! hh; exact (not_le_of_gt hv) (hc i hh)), hv⟩, rfl⟩
  rw [Nat.count_eq_card_filter_range, ← h, Finset.card_image_of_injective J (row_injective hinj t)]


private theorem count_partition {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ i, P i ↔ ¬ Q i) (n : ℕ) : Nat.count P n + Nat.count Q n = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, Nat.count_succ]
    by_cases hp : P n
    · rw [ite_eq_left hp, ite_eq_right ((h n).mp hp)]
      omega
    · have hq : Q n := by
        by_contra hn
        exact hp ((h n).mpr hn)
      rw [ite_eq_right hp, ite_eq_left hq]
      omega

private noncomputable def rankAt {X : ℕ → ℕ} {x : ℕ} (hx : x ∈ Set.range X) (t : ℕ) : ℕ :=
  Nat.count (fun i => x ≤ row X t i) (position hx t)

private theorem position_stays {X : ℕ → ℕ} (hinj : Function.Injective X)
    {x a t : ℕ} (hx : x ∈ Set.range X) (ha : row X a 0 = x) (ht : a ≤ t) : position hx t ≤ x := by
  obtain ⟨i, hi, he⟩ := stays (le_refl x) ⟨0, Nat.zero_le _, ha⟩ t ht
  exact (position_eq hinj hx he).trans_le hi

-- Above the cutoff x, the leader removes one entry before x unless it is x itself.
-- When x leads again, it is placed at index x. The hclean hypothesis ensures that
-- every smaller value is before it after reinsertion.
private theorem rankAt_balance {X : ℕ → ℕ} (hinj : Function.Injective X)
    {x t : ℕ} (hx : x ∈ Set.range X) (hp : position hx t ≤ x)
    (hclean : ∀ i, x ≤ i → x ≤ row X (t + 1) i) :
    rankAt hx (t + 1) + (if x ≤ row X t 0 then 1 else 0) = rankAt hx t +
      (x - (smaller X x).card + 1) * (if row X t 0 = x then 1 else 0) := by
  by_cases hy : row X t 0 = x
  · have h0 : position hx t = 0 := position_eq hinj hx hy
    have h1 : position hx (t + 1) = x := position_eq hinj hx (by simp [step, hy])
    have hr : rankAt hx (t + 1) = x - (smaller X x).card := by
      rw [rankAt, h1]
      have hpart := count_partition (P := fun i => x ≤ row X (t + 1) i)
        (Q := fun i => row X (t + 1) i < x) (fun i => not_lt.symm) x
      rw [count_small_value hinj hclean] at hpart
      omega
    rw [hr]
    simp [rankAt, h0, hy]
  · let p := position hx t
    have hv : row X t p = x := position_value hx t
    have hp0 : 0 < p := by
      by_contra! hc
      have he : p = 0 := by omega
      exact hy (he ▸ hv)
    have hre : (if row X t 0 = x then (1 : ℕ) else 0) = 0 := ite_eq_right hy
    rw [hre, Nat.mul_zero, Nat.add_zero]
    by_cases hl : p ≤ row X t 0
    · have hs : row X (t + 1) (p - 1) = x := by
        rw [step, ite_eq_left (by omega), Nat.sub_add_cancel (by omega), hv]
      rw [rankAt, position_eq hinj hx hs]
      exact count_shift_prefix X t p hp0 hl (fun v => x ≤ v)
    · have hs : row X (t + 1) p = x := by
        rw [step, ite_eq_right (by omega), ite_eq_right (by omega), hv]
      have hlt : row X t 0 < x := by change p ≤ x at hp; omega
      rw [rankAt, position_eq hinj hx hs, ite_eq_right (not_le_of_gt hlt), Nat.add_zero]
      exact count_rotation_prefix X t p (by omega) (fun v => x ≤ v)

private theorem count_lt_add_eq (X : ℕ → ℕ) (x n : ℕ) :
    Nat.count (fun t => row X t 0 < x + 1) n =
      Nat.count (fun t => row X t 0 < x) n + Nat.count (fun t => row X t 0 = x) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, Nat.count_succ, Nat.count_succ, ih]
    by_cases hlt : row X n 0 < x
    · rw [ite_eq_left (by omega : row X n 0 < x + 1), ite_eq_left hlt,
        ite_eq_right (by omega : row X n 0 ≠ x)]
      omega
    · by_cases he : row X n 0 = x
      · rw [ite_eq_left (by omega : row X n 0 < x + 1), ite_eq_right hlt, ite_eq_left he]
        omega
      · rw [ite_eq_right (by omega : ¬ row X n 0 < x + 1), ite_eq_right hlt, ite_eq_right he]
        omega



private noncomputable def hitFrequency (X : ℕ → ℕ) (x n : ℕ) : ℝ :=
  (Nat.count (fun t => row X t 0 = x) n : ℝ) / n

private noncomputable def belowFrequency (X : ℕ → ℕ) (x n : ℕ) : ℝ :=
  (Nat.count (fun t => row X t 0 < x) n : ℝ) / n

-- The sum of the per-step rank changes telescopes. Its bounded endpoint
-- correction vanishes after division by the number of steps.
private theorem combined_frequency {X : ℕ → ℕ} (hX : ∀ i, 0 < X i)
    (hinj : Function.Injective X) {x : ℕ} (hx : x ∈ Set.range X) :
    Tendsto (fun n : ℕ => ((x - (smaller X x).card + 1 : ℕ) : ℝ) * hitFrequency X x n +
      belowFrequency X x n) atTop (nhds 1) := by
  have hx' : ∃ j, X j = x := hx
  obtain ⟨j, hj⟩ := hx'
  let d := x - (smaller X x).card + 1
  obtain ⟨a, _, ha⟩ := reaches hX hinj j 0
  have ha' : row X a 0 = x := ha.trans hj
  obtain ⟨K, hK⟩ := eventually_atTop.mp (clean_tail hX hinj (x - 1))
  have xpos : 0 < x := hj ▸ hX j
  let b := max a K
  let G := fun n => Nat.count (fun t => x ≤ row X t 0) n
  let E := fun n => Nat.count (fun t => row X t 0 = x) n
  let err := fun n => (G n : ℝ) - (d : ℝ) * E n
  have hstep (n : ℕ) (hn : b ≤ n) :
      err (n + 1) + (rankAt hx (n + 1) : ℝ) = err n + rankAt hx n := by
    have hb := rankAt_balance hinj hx (position_stays hinj hx ha' (by omega : a ≤ n))
      (fun i hi => show x ≤ row X (n + 1) i from by
        have hk := hK (n + 1) (by omega) i (by omega)
        omega)
    have hh : (rankAt hx (n + 1) : ℝ) +
        ((if x ≤ row X n 0 then 1 else 0 : ℕ) : ℝ) =
        (rankAt hx n : ℝ) + (d : ℝ) * ((if row X n 0 = x then 1 else 0 : ℕ) : ℝ) := by
      exact_mod_cast hb
    dsimp only [err, G, E]
    rw [Nat.count_succ (fun t => x ≤ row X t 0), Nat.count_succ (fun t => row X t 0 = x)]
    push_cast at hh ⊢
    linarith only [hh]
  have ht (n : ℕ) (hn : b ≤ n) : err n + (rankAt hx n : ℝ) = err b + rankAt hx b := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [hstep n hn, ih]
  let c := err b + (rankAt hx b : ℝ)
  have hlo : ∀ᶠ n in atTop, c - x ≤ err n := by
    filter_upwards [eventually_ge_atTop b] with n hn
    have hbnd : rankAt hx n ≤ x :=
      (Nat.count_le (fun i => x ≤ row X n i)).trans
        (position_stays hinj hx ha' (by omega : a ≤ n))
    have hr : (rankAt hx n : ℝ) ≤ (x : ℝ) := by exact_mod_cast hbnd
    have htel := ht n hn
    dsimp only [c]
    linarith only [hr, htel]
  have hhi : ∀ᶠ n in atTop, err n ≤ c := by
    filter_upwards [eventually_ge_atTop b] with n hn
    have htel := ht n hn
    have hr : 0 ≤ (rankAt hx n : ℝ) := Nat.cast_nonneg _
    dsimp only [c]
    linarith only [hr, htel]
  have hz : Tendsto (fun n : ℕ => err n / n) atTop (nhds 0) :=
    tendsto_bdd_div_atTop_nhds_zero hlo hhi tendsto_natCast_atTop_atTop
  apply (show Tendsto (fun n : ℕ => 1 - err n / n) atTop (nhds 1) by
    simpa only [sub_zero] using tendsto_const_nhds.sub hz).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hs : (G n : ℝ) + (Nat.count (fun t => row X t 0 < x) n : ℝ) = (n : ℝ) := by
    exact_mod_cast count_partition (P := fun t => x ≤ row X t 0)
      (Q := fun t => row X t 0 < x) (fun _ => not_lt.symm) n
  simp only [hitFrequency, belowFrequency, err, E, ← mul_div_assoc, ← add_div]
  rw [← div_self hn', ← sub_div]
  congr 1
  linarith only [hs]


open Classical in
private noncomputable def remainingMass (X : ℕ → ℕ) (x : ℕ) : ℝ :=
  ∏ w ∈ Finset.range x,
    if w ∈ Set.range X then ((w - (smaller X w).card : ℕ) : ℝ) /
      ((w - (smaller X w).card + 1 : ℕ) : ℝ) else 1

open Classical in
private theorem hit_frequency_of_below {X : ℕ → ℕ} (hX : ∀ i, 0 < X i)
    (hinj : Function.Injective X) (x : ℕ)
    (hb : Tendsto (belowFrequency X x) atTop (nhds (1 - remainingMass X x))) :
    Tendsto (hitFrequency X x) atTop (nhds (if x ∈ Set.range X then remainingMass X x /
      ((x - (smaller X x).card + 1 : ℕ) : ℝ) else 0)) := by
  by_cases hx : x ∈ Set.range X
  · rw [ite_eq_left hx]
    let d : ℝ := (x - (smaller X x).card + 1 : ℕ)
    have hd : d ≠ 0 := by
      dsimp only [d]
      exact_mod_cast (by omega : x - (smaller X x).card + 1 ≠ 0)
    have hc := (combined_frequency hX hinj hx).sub hb
    rw [sub_sub_cancel] at hc
    apply (hc.div_const d).congr'
    exact Eventually.of_forall fun n => by
      change (d * hitFrequency X x n + belowFrequency X x n - belowFrequency X x n) / d =
        hitFrequency X x n
      rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hd]
  · rw [ite_eq_right hx]
    have he (n : ℕ) : Nat.count (fun t => row X t 0 = x) n = 0 := by
      apply (Nat.count_iff_forall_not (p := fun t => row X t 0 = x) (n := n)).mpr
      intro t _ he
      exact hx (row_range X t ▸ ⟨0, he⟩)
    have hz : hitFrequency X x = fun _ => 0 := by
      funext n
      simp [hitFrequency, he]
    rw [hz]
    exact tendsto_const_nhds

private theorem below_frequency_limit {X : ℕ → ℕ} (hX : ∀ i, 0 < X i)
    (hinj : Function.Injective X) (x : ℕ) :
    Tendsto (belowFrequency X x) atTop (nhds (1 - remainingMass X x)) := by
  classical
  induction x with
  | zero =>
    have h0 : belowFrequency X 0 = fun _ => 0 := by
      funext n
      simp [belowFrequency]
    rw [h0]
    simp [remainingMass]
  | succ x ih =>
    have ht := ih.add (hit_frequency_of_below hX hinj x ih)
    have he : belowFrequency X (x + 1) = fun n => belowFrequency X x n + hitFrequency X x n := by
      funext n
      simp only [belowFrequency, hitFrequency, count_lt_add_eq, Nat.cast_add, add_div]
    have hm : 1 - remainingMass X (x + 1) = 1 - remainingMass X x +
        (if x ∈ Set.range X then remainingMass X x /
          ((x - (smaller X x).card + 1 : ℕ) : ℝ) else 0) := by
      rw [remainingMass, Finset.prod_range_succ]
      change 1 - remainingMass X x * _ = _
      by_cases hx : x ∈ Set.range X
      · simp only [ite_eq_left hx, Nat.cast_add, Nat.cast_one]
        have hd : ((((x - (smaller X x).card : ℕ) : ℝ) + 1)) ≠ 0 := by positivity
        field_simp [hd]
        ring
      · simp [hx]
    rw [he, hm]
    exact ht

private theorem real_missing {X : ℕ → ℕ} (hinj : Function.Injective X) (x : ℕ) :
    ((x - (smaller X x).card : ℕ) : ℝ) = (x : ℝ) - Set.ncard {i | X i < x} := by
  rw [Nat.cast_sub (smaller_le X x), smaller_ncard X hinj x]

open Classical in
private theorem remainingMass_eq {X : ℕ → ℕ} (hinj : Function.Injective X) (x : ℕ) :
    remainingMass X x = ∏ w ∈ Finset.range x,
      if w ∈ Set.range X then
        ((w : ℝ) - Set.ncard {i | X i < w}) / ((w : ℝ) - Set.ncard {i | X i < w} + 1)
      else 1 := by
  classical
  unfold remainingMass
  apply Finset.prod_congr rfl
  intro w _
  simp only [Nat.cast_add, Nat.cast_one, real_missing hinj w]

end throwbackSequence_limiting_frequency_ne_zero

open throwbackSequence_limiting_frequency_ne_zero in
/-- **Every term has a nonzero limiting frequency.** Let $X = (x_0, x_1, \dots)$ be a sequence of
pairwise distinct positive integers, and let $T(X) = (t_0, t_1, \dots)$ be its throwback
sequence. Then for every $j$, the proportion $\#\{k < N : t_k = x_j\} / N$ of terms equal to
$x_j$ among the first $N$ terms of $T(X)$ converges, as $N \to \infty$, to a nonzero real number.

Source: Jesiah Darnell and Benjamin F. Dribus, *Throwback Sequences of Positive Integers*,
Journal of Integer Sequences 28 (2025), Article 25.5.1, Corollary 5
(`jis-2025-25.5.1-cor-5`). -/
public theorem throwbackSequence_limiting_frequency_ne_zero (X : ℕ → ℕ)
    (hX : ∀ n, 0 < X n) (hinj : Function.Injective X) (j : ℕ) :
    ∃ c : ℝ, c ≠ 0 ∧ Filter.Tendsto
      (fun N : ℕ =>
        ((((Finset.range N).filter fun k => throwbackSequence X k = X j).card : ℕ) : ℝ) / N)
      Filter.atTop (nhds c) := by
  obtain ⟨a, d, hd, ha, period⟩ := periodic_hits hX hinj j
  simpa only [Nat.count_eq_card_filter_range] using
    frequency_of_period (P := fun k => throwbackSequence X k = X j) hd ha period

open throwbackSequence_limiting_frequency_ne_zero in
open Classical in
/-- **Limiting frequencies in throwback sequences.** Let $X = (x_0, x_1, \dots)$ be a sequence of
pairwise distinct positive integers with throwback sequence $T(X) = (t_0, t_1, \dots)$, and for a
natural number $w$ let $\sigma(w)$ be the number of indices $i$ with $x_i < w$. Then for every
index $j$, writing $x = x_j$, the number of $k < N$ with $t_k = x$, divided by $N$, converges as
$N \to \infty$ to
$$f(x) = \frac{1}{x - \sigma(x) + 1} \prod_{w} \frac{w - \sigma(w)}{w - \sigma(w) + 1},$$
where the product runs over the values $w < x$ taken by $X$.

For a term $w$ of $X$, $\sigma(w)$ is the index of $w$ in the increasing rearrangement of $X$.

Source: Jesiah Darnell and Benjamin F. Dribus, *Throwback Sequences of Positive Integers*,
Journal of Integer Sequences 28 (2025), Article 25.5.1, Theorem 4 (`jis-2025-25.5.1-thm-4`). -/
public theorem throwbackSequence_limiting_frequency (X : ℕ → ℕ) (hX : ∀ n, 0 < X n)
    (hinj : Function.Injective X) (j : ℕ) :
    Filter.Tendsto
      (fun N : ℕ =>
        ((((Finset.range N).filter fun k => throwbackSequence X k = X j).card : ℕ) : ℝ) / N)
      Filter.atTop
      (nhds (1 / ((X j : ℝ) - Set.ncard {i | X i < X j} + 1) *
        ∏ w ∈ Finset.range (X j),
          if w ∈ Set.range X then
            ((w : ℝ) - Set.ncard {i | X i < w}) / ((w : ℝ) - Set.ncard {i | X i < w} + 1)
          else 1)) := by
  have h := hit_frequency_of_below hX hinj (X j) (below_frequency_limit hX hinj (X j))
  rw [ite_eq_left (show X j ∈ Set.range X from ⟨j, rfl⟩), remainingMass_eq hinj,
    Nat.cast_add, Nat.cast_one, real_missing hinj] at h
  convert h using 1
  · funext n
    simp only [hitFrequency, Nat.count_eq_card_filter_range, throwbackSequence, row]
    apply congrArg (fun s : Finset ℕ => (s.card : ℝ) / n)
    exact Finset.filter_congr fun _ _ => Iff.rfl
  · congr 1
    ring

end MetaMathlibExt
