/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import MathlibExt.Combinatorics.Additive.BoundedSubsequenceSumsPositive
import MathlibExt.Combinatorics.Additive.YangChen
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Fin.Tuple
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Positive sequences attaining the bounded subsequence-sum minimum

Pad by zeros to make the number of summands fixed. At equality, a pair exchange preserving
index sum preserves weight. Disjoint adjacent gaps can always be compared; adjacent gaps
sharing an index can be compared when that entry is repeated. In the exceptional four-entry
padded sequence the two middle counts are bits: the index sum determines the weight even
when the two inner entries have different gaps.

Source: Raj Kumar Mistri, *Subset and Subsequence Sums with Bounded Numbers of Terms*,
INTEGERS 24 (2024), A116, Theorem 17, pp. 25–26,
<https://math.colgate.edu/~integers/y116/y116.pdf#page=25>.
-/

namespace MetaMathlibExt
namespace PositiveSubsequence
open Finset
open scoped Pointwise

variable {k h : ℕ}

private abbrev idx (i : Fin k) : ℤ := i.val

private def Feasible (r : Fin k → ℕ) (h : ℕ) (s : Fin k → ℕ) : Prop :=
  (∀ i, s i ≤ r i) ∧ ∑ i, s i = h

private def weight (a : Fin k → ℤ) (s : Fin k → ℕ) := ∑ i, a i * s i

private lemma mem_sumset {a : Fin k → ℤ} {r : Fin k → ℕ} {z : ℤ} :
    z ∈ generalizedHFoldSumset a r h ↔ ∃ s, Feasible r h s ∧ weight a s = z := by
  rw [generalizedHFoldSumset_eq_image_coefficients]
  simp only [mem_image, mem_filter, mem_univ, true_and, nsmul_eq_mul]
  constructor
  · rintro ⟨s, length, rfl⟩
    exact ⟨fun i => (s i).val, ⟨fun i => Nat.le_of_lt_succ (s i).isLt, length⟩, by
      simp only [weight, mul_comm]⟩
  · rintro ⟨s, ⟨cap, count⟩, rfl⟩
    exact ⟨fun i => ⟨s i, Nat.lt_succ_of_le (cap i)⟩, count, by simp [weight, mul_comm]⟩

-- Pick h slots from the disjoint union of the coordinate capacities.
private lemma fill (r : Fin k → ℕ) (h : ℕ) (cap : h ≤ ∑ i, r i) : ∃ s, Feasible r h s := by
  induction h with
  | zero => exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp⟩
  | succ n ih =>
    obtain ⟨s, capS, count⟩ := ih (by omega)
    have free : ∃ i, s i < r i := by
      by_contra! all
      have := sum_le_sum (s := univ) (fun i _ => all i)
      omega
    obtain ⟨i, hi⟩ := free
    refine ⟨fun j => s j + if j = i then 1 else 0, fun j => ?_, ?_⟩
    · change s j + (if j = i then 1 else 0) ≤ r j
      split_ifs with same
      · subst j; exact hi
      · simpa using capS j
    · simp [sum_add_distrib, count]

-- If a tuple cannot move a token one slot right, all positions after its first
-- occupied position are full. Center the rank at that first position: then each
-- summand is already at its maximum. This proves the contrapositive move criterion.
private lemma upward {r s t : Fin k → ℕ} (hr : ∀ i, 0 < r i) (hh : 0 < h)
    (hs : Feasible r h s) (ht : Feasible r h t) (lt : weight idx s < weight idx t) :
    ∃ i j : Fin k, j.val = i.val + 1 ∧ 0 < s i ∧ s j < r j := by
  by_contra! stuck
  let F := univ.filter fun i => 0 < s i
  have ne : F.Nonempty := filter_nonempty_iff.mpr (sum_pos_iff.mp (hs.2.symm ▸ hh))
  let m := F.min' ne
  have occ : 0 < s m := (mem_filter.mp (F.min'_mem ne)).2
  have full (j : ℕ) (mj : m.val ≤ j) (jk : j < k) :
      0 < s ⟨j, jk⟩ ∧ (m.val < j → s ⟨j, jk⟩ = r ⟨j, jk⟩) := by
    induction j, mj using Nat.le_induction with
    | base => exact ⟨occ, by omega⟩
    | succ j _ ih =>
      have eq := le_antisymm (hs.1 ⟨j+1, jk⟩)
        (stuck ⟨j, by omega⟩ ⟨j+1, jk⟩ rfl (ih (by omega)).1)
      exact ⟨eq ▸ hr _, fun _ => eq⟩
  have centered (v : Fin k → ℕ) (fit : Feasible r h v) :
      ∑ i, (idx i - idx m) * v i = weight idx v - idx m * h := by
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, fit.2, weight]
  have le : ∑ i, (idx i - idx m) * t i ≤ ∑ i, (idx i - idx m) * s i := by
    apply sum_le_sum; intro i _
    rcases lt_trichotomy i m with im | rfl | mi
    · have sz : s i = 0 := by
        by_contra! nz
        exact im.not_ge (F.min'_le i (mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero nz⟩))
      simp only [sz, Nat.cast_zero, mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (by dsimp [idx]; omega) (Int.natCast_nonneg _)
    · simp
    · rw [(full i.val mi.le i.isLt).2 mi]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht.1 i) (by dsimp [idx]; omega)
  rw [centered t ht, centered s hs] at le; omega

-- The unit-transfer and complement arguments below are adapted from the coefficient
-- walks in the Yang–Chen direct bound. They are local to this proof.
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

private lemma upper_chain {r t : Fin k → ℕ} {h : ℕ} {a : Fin k → ℤ}
    (hr : ∀ i, 0 < r i) (hh : 0 < h) (ha : StrictMono a) (ht : Feasible r h t)
    (n : ℕ) (s : Fin k → ℕ) (hs : Feasible r h s) (hn : weight idx s + n ≤ weight idx t) :
    n + 1 ≤ ((generalizedHFoldSumset a r h).filter fun x => weight a s ≤ x).card := by
  have mem (v : Fin k → ℕ) (hv : Feasible r h v) : weight a v ∈ generalizedHFoldSumset a r h :=
    mem_sumset.mpr ⟨v, hv, rfl⟩
  induction n generalizing s with
  | zero => exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨mem s hs, le_rfl⟩⟩
  | succ n ih =>
    obtain ⟨i, j, hij, hi, hj⟩ := upward hr hh hs ht (by omega)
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

private lemma lower_chain {r s t : Fin k → ℕ} {h : ℕ} {a : Fin k → ℤ}
    (hr : ∀ i, 0 < r i) (hh : h < ∑ i, r i) (ha : StrictMono a)
    (hs : Feasible r h s) (ht : Feasible r h t)
    (n : ℕ) (hn : weight idx t + n ≤ weight idx s) :
    n + 1 ≤ ((generalizedHFoldSumset a r h).filter fun x => x ≤ weight a s).card := by
  let h' := (∑ i, r i) - h
  have hsteps := upper_chain hr (show 0 < h' by dsimp [h']; omega) ha (feasible_compl ht)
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

-- At the minimum cardinality, cutting at two distinct weights cannot leave the same
-- index sum on both sides: the two disjoint parts would together exceed the bound.
private lemma rank_lt {r : Fin k → ℕ} {a : Fin k → ℤ} (hr : ∀ i, 0 < r i)
    (hh : 0 < h) (ht : h < ∑ i, r i) (ha : StrictMono a)
    (extreme : (generalizedHFoldSumset a r h).card = (generalizedHFoldSumset idx r h).card)
    {s t : Fin k → ℕ} (hs : Feasible r h s) (ht' : Feasible r h t) (lt : weight a s < weight a t) :
    weight idx s < weight idx t := by
  let R := generalizedHFoldSumset idx r h
  have ne : R.Nonempty := ⟨_, mem_sumset.mpr ⟨s, hs, rfl⟩⟩
  obtain ⟨lo, hlo, elo⟩ := mem_sumset.mp (R.min'_mem ne)
  obtain ⟨hi, hhi, ehi⟩ := mem_sumset.mp (R.max'_mem ne)
  have left (v) (hv : Feasible r h v) : weight idx lo ≤ weight idx v :=
    elo ▸ R.min'_le _ (mem_sumset.mpr ⟨v, hv, rfl⟩)
  have right (v) (hv : Feasible r h v) : weight idx v ≤ weight idx hi :=
    ehi ▸ R.le_max' _ (mem_sumset.mpr ⟨v, hv, rfl⟩)
  have sub : R ⊆ Icc (weight idx lo) (weight idx hi) := by
    intro x hx
    exact mem_Icc.mpr ⟨elo ▸ R.min'_le _ hx, ehi ▸ R.le_max' _ hx⟩
  have bound := card_le_card sub
  rw [Int.card_Icc] at bound
  let S := generalizedHFoldSumset a r h
  let L := S.filter (· ≤ weight a s)
  let U := S.filter (weight a t ≤ ·)
  have dis : Disjoint L U := disjoint_left.mpr fun _ hx hy =>
    lt.not_ge ((mem_filter.mp hy).2.trans (mem_filter.mp hx).2)
  have total : L.card + U.card ≤ S.card := by
    rw [← card_union_of_disjoint dis]
    exact card_le_card (union_subset (filter_subset ..) (filter_subset ..))
  have ls := left s hs
  have tu := right t ht'
  have low := lower_chain hr ht ha hs hlo (weight idx s - weight idx lo).toNat (by omega)
  have high := upper_chain hr hh ha hhi (weight idx hi - weight idx t).toNat t ht' (by omega)
  change (generalizedHFoldSumset idx r h).card ≤ _ at bound
  change _ ≤ L.card at low
  change _ ≤ U.card at high
  change _ ≤ (generalizedHFoldSumset a r h).card at total
  omega

private def two (i j x : Fin k) : ℕ := (if x = i then 1 else 0) + (if x = j then 1 else 0)

private lemma pair_weight (b : Fin k → ℤ) (v : Fin k → ℕ) (i j : Fin k) :
    weight b (v + two i j) = weight b v + b i + b j := by
  simp [weight, two, Pi.add_apply, Nat.cast_add, mul_add, mul_ite, apply_ite Nat.cast,
    sum_add_distrib, add_assoc]

-- Reserve four slots (not necessarily four coordinates). Put the remaining h−2 terms
-- in the same slots in both sums and compare the inner pair against the outer pair.
private lemma pair_swap {r : Fin k → ℕ} {a : Fin k → ℤ} (hr : ∀ i, 0 < r i)
    (hh : 2 ≤ h) (ht : h + 2 ≤ ∑ i, r i) (ha : StrictMono a)
    (extreme : (generalizedHFoldSumset a r h).card = (generalizedHFoldSumset idx r h).card)
    (i j u v : Fin k) (deg : i.val + v.val = j.val + u.val)
    (room : ∀ x, two i v x + two j u x ≤ r x) : a j - a i = a v - a u := by
  let cut (x : Fin k) := two i v x + two j u x
  let rem (x : Fin k) := r x - cut x
  have sz : ∑ x, cut x = 4 := by simp [cut, two, sum_add_distrib]
  have avail : h - 2 ≤ ∑ x, rem x := by
    rw [show (∑ x, rem x) = (∑ x, r x) - ∑ x, cut x from sum_tsub_distrib _ (fun x _ => room x), sz]
    omega
  obtain ⟨t, ft⟩ := fill rem (h - 2) avail
  have fit (p q : Fin k) (le : ∀ x, two p q x ≤ cut x) : Feasible r h (t + two p q) := by
    constructor
    · intro x
      have cap : t x ≤ r x - cut x := ft.1 x
      have rc : cut x ≤ r x := room x
      have pq := le x
      change t x + two p q x ≤ r x
      omega
    · simp [Pi.add_apply, two, sum_add_distrib, ft.2]; omega
  have f₁ := fit i v (fun x => Nat.le_add_right ..)
  have f₂ := fit j u (fun x => Nat.le_add_left ..)
  have eq : weight idx (t + two i v) = weight idx (t + two j u) := by
    simp only [pair_weight, idx]; omega
  have cmp := @rank_lt k h r a hr (by omega) (by omega) ha extreme
  have same : weight a (t + two i v) = weight a (t + two j u) :=
    le_antisymm (le_of_not_gt fun lt => (cmp f₂ f₁ lt).ne eq.symm)
      (le_of_not_gt fun lt => (cmp f₁ f₂ lt).ne eq)
  simp only [pair_weight] at same; omega

private lemma compare_gaps {a : Fin k → ℤ} {r : Fin k → ℕ} (hr : ∀ i, 0 < r i)
    (hh : 2 ≤ h) (ht : h + 2 ≤ ∑ i, r i) (ha : StrictMono a)
    (extreme : (generalizedHFoldSumset a r h).card = (generalizedHFoldSumset idx r h).card)
    (i j u v : Fin k) (ij : j.val = i.val + 1) (uv : v.val = u.val + 1)
    (sep : j ≤ u) (touch : j = u → 2 ≤ r j) : a j - a i = a v - a u := by
  apply pair_swap hr hh ht ha extreme i j u v (by omega)
  have hj : i < j := Fin.mk_lt_mk.mpr (by omega)
  have hv : u < v := Fin.mk_lt_mk.mpr (by omega)
  have iu := hj.trans_le sep; have jv := sep.trans_lt hv
  have iv := iu.trans hv
  intro x
  by_cases xj : x = j
  · subst x; by_cases ju : j = u
    · subst u; simpa [two, hj.ne', jv.ne] using touch rfl
    · simpa [two, hj.ne', jv.ne, ju] using (show 1 ≤ r j from hr j)
  · by_cases xi : x = i
    · subst x; simpa [two, hj.ne, iu.ne, iv.ne] using (show 1 ≤ r i from hr i)
    · by_cases xu : x = u
      · subst x; simpa [two, xi, xj, hv.ne] using (show 1 ≤ r u from hr u)
      · by_cases xv : x = v
        · subst x; simpa [two, xi, xj, xu] using (show 1 ≤ r v from hr v)
        · simp [two, xi, xj, xu, xv]

private abbrev pad {n : ℕ} (b : Fin n → ℤ) : Fin (n + 1) → ℤ := Fin.cons 0 b

private abbrev EqualSize {n : ℕ} (b : Fin n → ℤ) (r : Fin (n + 1) → ℕ) (h : ℕ) :=
  (generalizedHFoldSumset (pad b) r h).card = (generalizedHFoldSumset idx r h).card

private def gap {n : ℕ} (b : Fin n → ℤ) (i : Fin n) := pad b i.succ - pad b i.castSucc

private lemma exchange {b : Fin k → ℤ} (hm : StrictMono b) (pos : ∀ i, 0 < b i)
    {r : Fin (k + 1) → ℕ} (hr : ∀ i, 0 < r i) (hh : 2 ≤ h) (total : h + 2 ≤ ∑ i, r i)
    (eqn : EqualSize b r h) (i j : Fin k) (lt : i < j)
    (room : i.val + 1 = j.val → 2 ≤ r j.castSucc) : gap b i = gap b j := by
  apply compare_gaps hr hh total (Fin.strictMono_cons.mpr ⟨pos, hm⟩) eqn
    i.castSucc i.succ j.castSucc j.succ rfl rfl (show i.val + 1 ≤ j.val from lt)
  intro e; have v := congrArg Fin.val e
  rw [e]; exact room v

-- Two strictly increasing enumerations of the same finite set coincide in each position.

private lemma ordered_eq {f g : Fin k → ℤ} (hf : StrictMono f) (hg : StrictMono g)
    (eqn : univ.image f = univ.image g) : f = g := by
  let A := univ.image g
  have sz : A.card = k := (card_image_of_injective _ hg.injective).trans (by simp)
  have left := orderEmbOfFin_unique sz (f := f) (fun i => by
    change f i ∈ univ.image g; rw [← eqn]; exact mem_image_of_mem _ (mem_univ i)) hf
  exact left.trans (orderEmbOfFin_unique sz (f := g)
    (fun i => mem_image_of_mem _ (mem_univ i)) hg).symm

private def multiples (k : ℕ) (d : ℤ) (i : Fin k) := ((i.val : ℤ) + 1) * d

private lemma multiples_image (d : ℤ) : univ.image (multiples k d) = d • Icc 1 (k : ℤ) := by
  rw [smul_finset_def]; ext x
  simp only [mem_image, mem_univ, true_and, mem_Icc, smul_eq_mul, multiples]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨(i.val : ℤ) + 1, ⟨by omega, by have := i.isLt; omega⟩, mul_comm ..⟩
  · rintro ⟨z, ⟨lo, hi⟩, rfl⟩; let i : Fin k := ⟨(z - 1).toNat, by omega⟩
    refine ⟨i, ?_⟩; dsimp [i]; rw [Int.toNat_of_nonneg (by omega), sub_add_cancel, mul_comm]

private lemma multiples_mono {d : ℤ} (hd : 0 < d) : StrictMono (multiples k d) := by
  intro i j hij; apply mul_lt_mul_of_pos_right _ hd
  have : (i.val : ℤ) < j.val := by exact_mod_cast hij
  omega

private lemma multiples_exact (d : ℤ) (hd : 0 < d) (r : Fin (k + 1) → ℕ) (h : ℕ) :
    EqualSize (multiples k d) r h := by
  let f (z : ℤ) := z * d
  have val (i : Fin (k + 1)) : pad (multiples k d) i = idx i * d := by
    refine Fin.cases (by simp [pad, idx]) (fun j => ?_) i
    simp [pad, multiples, idx]
  have wt (v : Fin (k + 1) → ℕ) : weight (pad (multiples k d)) v = f (weight idx v) := by
    simp only [weight, val, f, sum_mul]; apply sum_congr rfl; intro x _; ac_rfl
  have eqn : generalizedHFoldSumset (pad (multiples k d)) r h =
      (generalizedHFoldSumset idx r h).image f := by
    ext z; rw [mem_sumset, mem_image]; constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨_, mem_sumset.mpr ⟨v, hv, rfl⟩, (wt v).symm⟩
    · rintro ⟨_, hz, rfl⟩; obtain ⟨v, hv, rfl⟩ := mem_sumset.mp hz; exact ⟨v, hv, wt v⟩
  unfold EqualSize; rw [eqn, card_image_of_injective _ (mul_left_injective₀ hd.ne')]

private lemma equal_gaps {b : Fin k → ℤ} (d : ℤ) (eqn : ∀ i, gap b i = d) : b = multiples k d := by
  have term (i : Fin (k + 1)) : pad b i = (i.val : ℤ) * d := by
    induction i using Fin.induction with
    | zero => simp [pad]
    | succ i ih =>
      have st := eqn i
      unfold gap at st
      rw [Fin.val_succ]; push_cast
      change pad b i.castSucc = (i.val : ℤ) * d at ih
      linear_combination ih + st
  exact funext fun i => by simpa [pad, multiples] using term i.succ

private lemma dilate_iff {b : Fin k → ℤ} {r : Fin (k + 1) → ℕ} (hm : StrictMono b)
    (pos : ∀ i, 0 < b i) (hk : 0 < k) (forward : EqualSize b r h → ∀ i, gap b i = b ⟨0, hk⟩) :
    EqualSize b r h ↔ ∃ d : ℤ, 0 < d ∧ univ.image b = d • Icc 1 (k : ℤ) := by
  constructor
  · intro he; let d := b ⟨0, hk⟩; refine ⟨d, pos _, ?_⟩
    have e := equal_gaps d (forward he)
    exact (congrArg (fun f : Fin k → ℤ => univ.image f) e).trans (multiples_image d)
  · rintro ⟨d, hd, hs⟩
    have e := ordered_eq hm (multiples_mono hd) (hs.trans (multiples_image d).symm)
    rw [e]; exact multiples_exact d hd r h

private lemma triple_iff (b : Fin 3 → ℤ) (hm : StrictMono b) (pos : ∀ i, 0 < b i) :
    b 2 = b 0 + b 1 ↔ ∃ x y : ℤ, 0 < x ∧ x < y ∧ univ.image b = {x, y, x + y} := by
  constructor
  · intro h; refine ⟨b 0, b 1, pos _, hm (by decide), ?_⟩
    ext z; simp [Fin.exists_fin_succ, h, eq_comm]
  · rintro ⟨x, y, hx, hxy, he⟩
    let f : Fin 3 → ℤ := ![x, y, x + y]
    have fm : StrictMono f := by
      apply Fin.strictMono_iff_lt_succ.mpr; intro i; fin_cases i <;> simp [f] <;> omega
    have im : univ.image f = {x, y, x + y} := by ext z; simp [Fin.exists_fin_succ, f, eq_comm]
    have e := ordered_eq hm fm (he.trans im.symm); rw [e]; rfl

-- With two middle bits, rank = u + 2v + 3w uniquely determines u + w and v + w.
-- The common weight is a linear combination of these two integers, also in the
-- carry case (u, v, w) = (1, 1, j) versus (0, 0, j + 1).

private lemma triple_exact (b : Fin 3 → ℤ) (hm : StrictMono b) (pos : ∀ i, 0 < b i)
    (r : Fin 4 → ℕ) (hr : ∀ i, 0 < r i) (hh : 0 < h) (room : h ≤ ∑ i, r i)
    (bit1 : r 1 = 1) (bit2 : r 2 = 1) (eqn : b 2 = b 0 + b 1) : EqualSize b r h := by
  let a := pad b
  let S := generalizedHFoldSumset a r h
  let I := generalizedHFoldSumset idx r h
  have canon {s t : Fin 4 → ℕ} (hs : Feasible r h s) (ht : Feasible r h t)
      (rank : weight idx s = weight idx t) :
      weight a s = weight a t := by
    have s1 := hs.1 1; have s2 := hs.1 2; have t1 := ht.1 1; have t2 := ht.1 2
    simp only [weight, Fin.sum_univ_four, idx] at rank
    norm_num at rank
    have x : (s 1 : ℤ) + s 3 = t 1 + t 3 := by omega
    have y : (s 2 : ℤ) + s 3 = t 2 + t 3 := by omega
    change (∑ i : Fin 4, a i * (s i : ℤ)) = ∑ i : Fin 4, a i * (t i : ℤ)
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    change 0 * _ + b 0 * _ + b 1 * _ + b 2 * _ = 0 * _ + b 0 * _ + b 1 * _ + b 2 * _
    rw [eqn]; linear_combination (b 0) * x + (b 1) * y
  classical
  have fits (z) (hz : z ∈ S) := mem_sumset.mp hz
  let pick (z : ℤ) := if hz : z ∈ S then weight idx (fits z hz).choose else 0
  have bound : S.card ≤ I.card := by
    apply card_le_card_of_injOn pick
    · intro z hz; change z ∈ S at hz
      exact mem_sumset.mpr ⟨_, (fits z hz).choose_spec.1, by simp [pick, hz]⟩
    · intro x hx y hy eq
      rw [show pick x = _ from dite_eq_left hx, show pick y = _ from dite_eq_left hy] at eq
      have equal := canon (fits x hx).choose_spec.1 (fits y hy).choose_spec.1 eq
      exact (fits x hx).choose_spec.2.symm.trans (equal.trans (fits y hy).choose_spec.2)
  obtain ⟨lb, ib⟩ := yangChen_card_generalizedHFoldSumset_ge_and_eq_indices r hr h hh room
  have lo := lb a (Fin.strictMono_cons.mpr ⟨pos, hm⟩); change S.card = I.card
  change (I.card : ℤ) = _ at ib; change _ ≤ (S.card : ℤ) at lo; omega

private lemma first_gap {b : Fin k → ℤ} (hk : 0 < k) : gap b ⟨0, hk⟩ = b ⟨0, hk⟩ := by
  change b ⟨0, hk⟩ - 0 = b ⟨0, hk⟩; simp

-- In four or more gaps, gap 0 meets every gap except gap 1 disjointly, and gap 3
-- compares 0 and 1 indirectly. No multiplicity of two is needed here.

private lemma long_case {b : Fin k → ℤ} (hm : StrictMono b) (pos : ∀ i, 0 < b i)
    {r : Fin (k + 1) → ℕ} (hr : ∀ i, 0 < r i) (hh : 2 ≤ h) (tot : h + 2 ≤ ∑ i, r i) (hk : 4 ≤ k) :
    EqualSize b r h ↔ ∃ d : ℤ, 0 < d ∧ univ.image b = d • Icc 1 (k : ℤ) := by
  apply dilate_iff hm pos (by omega)
  intro he i
  let z : Fin k := ⟨0, by omega⟩; let u : Fin k := ⟨1, by omega⟩; let w : Fin k := ⟨3, by omega⟩
  have cmp := exchange hm pos hr hh tot he
  have first : gap b z = b z := first_gap _
  apply Eq.trans _ first
  by_cases iz : i.val = 0
  · rw [show i = z from Fin.ext iz]
  by_cases iu : i.val = 1
  · rw [show i = u from Fin.ext iu]
    exact (cmp u w (by change 1 < 3; decide) (by simp [u, w])).trans
      (cmp z w (by change 0 < 3; decide) (by simp [z, w])).symm
  · exact (cmp z i (show 0 < i.val from Nat.pos_of_ne_zero iz) (fun e => (iu e.symm).elim)).symm

private lemma three_gaps {b : Fin 3 → ℤ} (hm : StrictMono b) (pos : ∀ i, 0 < b i)
    {r : Fin 4 → ℕ} (hr : ∀ i, 0 < r i) (hh : 2 ≤ h) (tot : h + 2 ≤ ∑ i, r i) :
    (r 1 = 1 → r 2 = 1 → (EqualSize b r h ↔
      ∃ x y : ℤ, 0 < x ∧ x < y ∧ univ.image b = {x, y, x + y})) ∧
    (2 ≤ r 1 ∨ 2 ≤ r 2 → (EqualSize b r h ↔
      ∃ d : ℤ, 0 < d ∧ univ.image b = d • Icc 1 (3 : ℤ))) := by
  have outer (he : EqualSize b r h) : gap b 0 = gap b 2 :=
    exchange hm pos hr hh tot he 0 2 (by decide) (by intro e; norm_num at e)
  constructor
  · intro a c; rw [← triple_iff b hm pos]; constructor
    · intro he; have g := outer he; change b 0 - 0 = b 2 - b 1 at g; omega
    · exact triple_exact b hm pos r hr (by omega) (by omega) a c
  · intro thick; apply dilate_iff hm pos (by decide)
    intro he i; have e := outer he
    have mid : gap b 1 = gap b 0 := by
      rcases thick with left | right
      · exact (exchange hm pos hr hh tot he 0 1 (by decide) (fun _ => left)).symm
      · exact (exchange hm pos hr hh tot he 1 2 (by decide) (fun _ => right)).trans e.symm
    have zero : gap b 0 = b 0 := first_gap _
    fin_cases i
    · exact zero
    · exact mid.trans zero
    · exact e.symm.trans zero

end PositiveSubsequence
open Finset PositiveSubsequence
open scoped Pointwise

/-- **Inverse theorem for bounded subsequence sums of positive sequences.** Let $k \ge 2$, let
$a_1 < \dots < a_k$ be positive integers and $A = \{a_1, \dots, a_k\}$, let $t_1, \dots, t_k$ be
positive integers, let $\mathcal{A}$ be the sequence in which each $a_i$ occurs $t_i$ times, and
let $h = t_1 + \dots + t_k$. Let $\alpha, \beta$ be natural numbers with
$1 \le \alpha \le h - 2$, $\beta \le h - 2$ and $\alpha + \beta \le h - 1$, put
$\bar r = (h - \alpha - \beta, t_1, \dots, t_k)$, and write $E$ for the equality
$|\Sigma^\beta_\alpha(\mathcal{A})| = L(\bar r, h - \beta)$, where $L$ is the Yang–Chen bound.
For an integer $e$ and a set $X$ write $e \cdot X = \{e x : x \in X\}$. Then:
(a) if $k = 2$ and $t_1 = 1$, then $E$ holds; if $k = 2$ and $t_1 \ge 2$, then $E$ holds if and
only if $A = e \cdot \{1, 2\}$ for some integer $e > 0$;
(b) if $k = 3$ and $t_1 = t_2 = 1$, then $E$ holds if and only if $A = \{x, y, x + y\}$ for some
integers $0 < x < y$; if $k = 3$ and $t_1 \ge 2$ or $t_2 \ge 2$, then $E$ holds if and only if
$A = e \cdot \{1, 2, 3\}$ for some integer $e > 0$;
(c) if $k \ge 4$, then $E$ holds if and only if $A = e \cdot \{1, 2, \dots, k\}$ for some integer
$e > 0$.

Source: Raj Kumar Mistri, *Subset and Subsequence Sums with Bounded Numbers of Terms*, INTEGERS 24
(2024), Article A116, Theorem 17 (`integers-2024-A116-thm-17`). -/
public theorem boundedSubsequenceSums_inverse_of_pos {k : ℕ} (hk : 2 ≤ k)
    (b : Fin k → ℤ) (hb : StrictMono b) (hbpos : ∀ i, 0 < b i) (t : Fin k → ℕ)
    (ht : ∀ i, 0 < t i) (h : ℕ) (hh : h = ∑ i, t i) (α β : ℕ) (hα : 1 ≤ α) (hα2 : α + 2 ≤ h)
    (hβ : β + 2 ≤ h) (hαβ : α + β + 1 ≤ h) :
    (∀ hk2 : k = 2, t ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hk⟩ = 1 →
      ((boundedSubsequenceSums α β (repetitionSequence b t)).card : ℤ) =
        yangChenBound (Fin.cons (h - α - β) t : Fin (k + 1) → ℕ) (h - β)) ∧
    (∀ hk2 : k = 2, 2 ≤ t ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hk⟩ →
      (((boundedSubsequenceSums α β (repetitionSequence b t)).card : ℤ) =
          yangChenBound (Fin.cons (h - α - β) t : Fin (k + 1) → ℕ) (h - β) ↔
        ∃ e : ℤ, 0 < e ∧ Finset.univ.image b = e • Finset.Icc 1 (2 : ℤ))) ∧
    (∀ hk3 : k = 3, t ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hk⟩ = 1 →
      t ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hk⟩ = 1 →
      (((boundedSubsequenceSums α β (repetitionSequence b t)).card : ℤ) =
          yangChenBound (Fin.cons (h - α - β) t : Fin (k + 1) → ℕ) (h - β) ↔
        ∃ x y : ℤ, 0 < x ∧ x < y ∧ Finset.univ.image b = {x, y, x + y})) ∧
    (∀ hk3 : k = 3, 2 ≤ t ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hk⟩ ∨
      2 ≤ t ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hk⟩ →
      (((boundedSubsequenceSums α β (repetitionSequence b t)).card : ℤ) =
          yangChenBound (Fin.cons (h - α - β) t : Fin (k + 1) → ℕ) (h - β) ↔
        ∃ e : ℤ, 0 < e ∧ Finset.univ.image b = e • Finset.Icc 1 (3 : ℤ))) ∧
    (4 ≤ k →
      (((boundedSubsequenceSums α β (repetitionSequence b t)).card : ℤ) =
          yangChenBound (Fin.cons (h - α - β) t : Fin (k + 1) → ℕ) (h - β) ↔
        ∃ e : ℤ, 0 < e ∧ Finset.univ.image b = e • Finset.Icc 1 (k : ℤ))) := by
  let r := (Fin.cons (h - α - β) t : Fin (k + 1) → ℕ)
  let m := h - β
  have hr (i : Fin (k + 1)) : 0 < r i := Fin.cases (by change 0 < h - α - β; omega) ht i
  have hm : 2 ≤ m := by dsimp [m]; omega
  have cap : m + 2 ≤ ∑ i, r i := by
    simp only [r, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← hh]; dsimp [m]; omega
  have lower := (yangChen_card_generalizedHFoldSumset_ge_and_eq_indices r hr m
    (by omega) (by omega)).2
  have padded := boundedSubsequenceSums_eq_generalizedHFoldSumset_of_zero_not_mem b hb.injective
    (fun i => (hbpos i).ne') t ht h hh α β hα hαβ
  have cut : ((boundedSubsequenceSums α β (repetitionSequence b t)).card : ℤ) = yangChenBound r m ↔
      EqualSize b r m := by
    rw [padded, ← lower]; exact Nat.cast_inj (R := ℤ)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl one; rw [padded]
    exact (yangChen_card_generalizedHFoldSumset_eq_three _ (Fin.strictMono_cons.mpr ⟨hbpos, hb⟩)
      r hr m hm (by have c : m + 2 ≤ ∑ i : Fin 3, r i := cap; rwa [Fin.sum_univ_three] at c)).1 one
  · rintro rfl rep; rw [cut]; apply dilate_iff hb hbpos (by decide)
    intro he i; have cmp := exchange hb hbpos hr hm cap he 0 1 (by decide) (fun _ => rep)
    have zero : gap b 0 = b 0 := first_gap _
    fin_cases i
    · exact zero
    · exact cmp.symm.trans zero
  · rintro rfl one two; rw [cut]; exact (three_gaps hb hbpos hr hm cap).1 one two
  · rintro rfl thick; rw [cut]; exact (three_gaps hb hbpos hr hm cap).2 thick
  · intro big; rw [cut]; exact long_case hb hbpos hr hm cap big

end MetaMathlibExt
