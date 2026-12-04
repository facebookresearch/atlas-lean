/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Irrationality of rising-product series (Erdős Problem 270)

Erdős Problem 270: let `f(n) → ∞`. Is `∑_{n ≥ 1} 1/((n + 1) ⋯ (n + f(n)))` irrational?
-/

module

public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

@[expose] public section

namespace MathlibExt.NumberTheory.RisingProductSeriesIrrationalErdosProblem270Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #270, https://www.erdosproblems.com/270 (status
DISPROVED (LEAN)); P. Erdős and R. L. Graham, Old and new problems and results in combinatorial
number theory (1980), p. 66. UnsolvedMath record UM-30006800 (`EP-270`), dataset ulamai/UnsolvedMath
v1.8.0.

`f : ℕ → ℕ` with `f n → ∞`; the term with index `m` is the source's term `n = m + 1`, i.e. `1 / ∏_{i
= n + 1}^{n + f n} i`. Since `f n ≥ 2` eventually, the series converges, so the `tsum` is the actual
sum. Compared with the formal-conjectures statement `ErdosProblems/270.lean` (equivalent; no code
imported).
-/

open Filter Finset Topology

/-- The series `∑_{n ≥ 1} 1 / ((n + 1)(n + 2) ⋯ (n + f n))`; the term with index `m` is the
source's term `n = m + 1`. -/
noncomputable def risingProductSeries (f : ℕ → ℕ) : ℝ :=
  ∑' m : ℕ, 1 / ∏ i ∈ Finset.Ioc (m + 1) (m + 1 + f (m + 1)), (i : ℝ)

/-- Erdős Problem 270: if `f n → ∞` then `∑_{n ≥ 1} 1 / ((n + 1) ⋯ (n + f n))` is irrational. -/
def risingProductSeriesIrrational : Prop :=
  ∀ f : ℕ → ℕ, Tendsto f atTop atTop → Irrational (risingProductSeries f)

/-!
We begin with a summable baseline. Each stage can lower the product length at finitely many
indices in a separate dyadic progression. A finite subsum at each stage leaves a positive
remainder smaller than the capacity available at the next stage. Choosing the target by
rational density avoids having to prescribe the value of the counterexample in advance.
-/

/-- If every term fits inside the remaining tail, a finite subsum approximates a positive
amount from strictly below. Skipping a term equal to the entire remainder preserves positivity. -/
private theorem exists_finite_subsum_below (a : ℕ → ℝ) (ha : Summable a)
    (hfit : ∀ n, a n ≤ ∑' k, a (n + 1 + k))
    {r ε : ℝ} (hr : 0 < r) (hrsum : r ≤ ∑' k, a k) (hε : 0 < ε) :
    ∃ s : Finset ℕ, 0 < r - ∑ i ∈ s, a i ∧ r - ∑ i ∈ s, a i < ε := by
  classical
  let tail (n : ℕ) := ∑' k, a (k + n)
  have hsplit (n : ℕ) : tail n = a n + tail (n + 1) := by
    have hs : Summable (fun k => a (k + n)) := (summable_nat_add_iff n).2 ha
    simpa [tail, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hs.tsum_eq_zero_add
  have hdom (n : ℕ) : a n ≤ tail (n + 1) := by
    simpa only [tail, Nat.add_comm (n + 1)] using hfit n
  have hgreedy (n : ℕ) : ∃ s ⊆ range n, 0 < r - ∑ i ∈ s, a i ∧
      r - ∑ i ∈ s, a i ≤ tail n := by
    induction n with
    | zero => exact ⟨∅, empty_subset _, by simpa using hr, by simpa [tail] using hrsum⟩
    | succ n hn =>
      obtain ⟨s, hs, hspos, hsle⟩ := hn
      by_cases htake : a n < r - ∑ i ∈ s, a i
      · have hnot : n ∉ s := fun hn => notMem_range_self (hs hn)
        refine ⟨insert n s, ?_, ?_, ?_⟩
        · intro i hi
          rcases mem_insert.mp hi with rfl | hi
          · exact mem_range.mpr (Nat.lt_succ_self _)
          · exact mem_range.mpr ((mem_range.mp (hs hi)).trans (Nat.lt_succ_self n))
        · rw [sum_insert hnot]
          linarith
        · rw [sum_insert hnot]
          have h := hsplit n
          linarith
      · refine ⟨s, hs.trans (range_mono (Nat.le_succ n)), hspos, ?_⟩
        exact (le_of_not_gt htake).trans (hdom n)
  have ht : Tendsto tail atTop (𝓝 0) := tendsto_sum_nat_add a
  obtain ⟨n, hn⟩ := ((tendsto_order.1 ht).2 ε hε).exists
  obtain ⟨s, _, hpos, hle⟩ := hgreedy n
  exact ⟨s, hpos, hle.trans_lt hn⟩

/-- Successive finite subsums can spend an initial remainder while keeping enough capacity in
reserve for the next stage. The geometric tolerance forces the remainders to tend to zero. -/
private theorem exists_stage_subsums (a : ℕ → ℕ → ℝ) (hs : ∀ j, Summable (a j))
    (hpos : ∀ j n, 0 < a j n)
    (hfit : ∀ j n, a j n ≤ ∑' k, a j (n + 1 + k))
    {r : ℝ} (hr : 0 < r) (hc : r ≤ ∑' k, a 0 k) :
    ∃ s : ℕ → Finset ℕ,
      Tendsto (fun n => ∑ j ∈ range n, ∑ l ∈ s j, a j l) atTop (𝓝 r) := by
  classical
  let cap (j : ℕ) := ∑' k, a j k
  have hcap (j : ℕ) : 0 < cap j :=
    (hpos j 0).trans_le ((hs j).le_tsum 0 fun k _ => (hpos j k).le)
  let State (j : ℕ) := {x : ℝ // 0 < x ∧ x ≤ cap j}
  have hstep (j : ℕ) (x : State j) : ∃ s : Finset ℕ,
      0 < x.1 - ∑ i ∈ s, a j i ∧
      x.1 - ∑ i ∈ s, a j i < min (cap (j + 1)) ((1 / 2 : ℝ) ^ (j + 1)) :=
    exists_finite_subsum_below (a j) (hs j) (hfit j) x.2.1 x.2.2
      (lt_min (hcap (j + 1)) (by positivity))
  choose pick hpick using hstep
  let next (j : ℕ) (x : State j) : State (j + 1) :=
    ⟨x.1 - ∑ l ∈ pick j x, a j l, (hpick j x).1,
      ((hpick j x).2.trans_le (min_le_left _ _)).le⟩
  let rem : (j : ℕ) → State j := Nat.rec (motive := State) ⟨r, hr, hc⟩ next
  let s (j : ℕ) := pick j (rem j)
  have hzero : (rem 0).1 = r := rfl
  have hrec (j : ℕ) : (rem (j + 1)).1 = (rem j).1 - ∑ l ∈ s j, a j l := rfl
  have hsmall : ∀ᶠ j : ℕ in atTop, (rem j).1 ≤ (1 / 2 : ℝ) ^ j := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [hrec]
    exact ((hpick i (rem i)).2.trans_le (min_le_right _ _)).le
  have hlim : Tendsto (fun j => (rem j).1) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun j => (rem j).2.1.le) hsmall
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hsum (n : ℕ) : (∑ j ∈ range n, ∑ l ∈ s j, a j l) = r - (rem n).1 := by
    induction n with
    | zero => simp [hzero]
    | succ n ih => rw [sum_range_succ, ih, hrec]; ring
  refine ⟨s, ?_⟩
  simp_rw [hsum]
  simpa using tendsto_const_nhds.sub hlim

private noncomputable def productTerm (n k : ℕ) : ℝ :=
  1 / ∏ i ∈ Finset.Ioc n (n + k), (i : ℝ)

private theorem productTerm_denom_pos (n k : ℕ) :
    0 < ∏ i ∈ Finset.Ioc n (n + k), (i : ℝ) := by
  apply Finset.prod_pos
  intro i hi
  exact_mod_cast (show 0 < i from lt_of_le_of_lt (Nat.zero_le n) (Finset.mem_Ioc.mp hi).1)

private theorem productTerm_pos (n k : ℕ) : 0 < productTerm n k :=
  one_div_pos.mpr (productTerm_denom_pos n k)

private theorem productTerm_le_succ_pow (n k : ℕ) :
    productTerm n k ≤ 1 / ((n : ℝ) + 1) ^ k := by
  unfold productTerm
  apply one_div_le_one_div_of_le (by positivity)
  calc
    ((n : ℝ) + 1) ^ k = ∏ _i ∈ Finset.Ioc n (n + k), ((n : ℝ) + 1) := by
      rw [Finset.prod_const, Nat.card_Ioc, Nat.add_sub_cancel_left]
    _ ≤ ∏ i ∈ Finset.Ioc n (n + k), (i : ℝ) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) ?_
      intro i hi
      exact_mod_cast (show n + 1 ≤ i from Nat.succ_le_of_lt (Finset.mem_Ioc.mp hi).1)

private theorem productTerm_bound (n k : ℕ) (hk : 2 ≤ k) :
    productTerm n k ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
  refine (productTerm_le_succ_pow n k).trans (one_div_le_one_div_of_le (by positivity) ?_)
  exact pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg n)) hk

private theorem one_div_pow_le_productTerm (n k : ℕ) (x : ℝ)
    (hx : (n : ℝ) + (k : ℝ) ≤ x) : 1 / x ^ k ≤ productTerm n k := by
  unfold productTerm
  refine one_div_le_one_div_of_le (productTerm_denom_pos n k) ?_
  calc
    (∏ i ∈ Finset.Ioc n (n + k), (i : ℝ)) ≤ ∏ _i ∈ Finset.Ioc n (n + k), x := by
      refine Finset.prod_le_prod₀ (fun i _ ↦ Nat.cast_nonneg i) ?_
      intro i hi
      have h : (i : ℝ) ≤ (n : ℝ) + (k : ℝ) := by
        exact_mod_cast (Finset.mem_Ioc.mp hi).2
      exact h.trans hx
    _ = x ^ k := by rw [Finset.prod_const, Nat.card_Ioc, Nat.add_sub_cancel_left]

private theorem productTerm_le_half (n a b : ℕ) (ha : 1 ≤ a) (hab : a < b) :
    productTerm n b ≤ productTerm n a / 2 := by
  have hsubset : ({n + b} : Finset ℕ) ⊆ Finset.Ioc (n + a) (n + b) := by
    intro i hi
    rw [Finset.mem_singleton] at hi
    subst i
    exact Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩
  have hextra : (2 : ℝ) ≤ ∏ i ∈ Finset.Ioc (n + a) (n + b), (i : ℝ) := by
    calc
      (2 : ℝ) ≤ ((n + b : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n + b by omega)
      _ = ∏ i ∈ ({n + b} : Finset ℕ), (i : ℝ) := by simp
      _ ≤ ∏ i ∈ Finset.Ioc (n + a) (n + b), (i : ℝ) := by
        refine Finset.prod_le_prod_of_subset_of_one_le₀ hsubset (fun i _ ↦ Nat.cast_nonneg i) ?_
        intro i hi _
        have hi' := (Finset.mem_Ioc.mp hi).1
        exact_mod_cast (show 1 ≤ i by omega)
  unfold productTerm
  rw [← Finset.prod_Ioc_consecutive (fun i : ℕ ↦ (i : ℝ))
    (show n ≤ n + a by omega) (show n + a ≤ n + b by omega)]
  let d : ℝ := ∏ i ∈ Finset.Ioc n (n + a), (i : ℝ)
  have hd : 0 < d := productTerm_denom_pos n a
  change 1 / (d * ∏ i ∈ Finset.Ioc (n + a) (n + b), (i : ℝ)) ≤ (1 / d) / 2
  calc
    _ ≤ 1 / (d * 2) :=
      one_div_le_one_div_of_le (mul_pos hd (by norm_num))
        (mul_le_mul_of_nonneg_left hextra hd.le)
    _ = (1 / d) / 2 := by field_simp [hd.ne']

-- The block of `2^(j+3)` later indices has spacing `2^(j+1)`.
private def dyadicCutoff (j : ℕ) : ℕ :=
  2 ^ (j + 1) * 2 ^ (j + 3) + (j + 2)

private def dyadicIndex (j l : ℕ) : ℕ :=
  2 ^ j * (2 * (dyadicCutoff j + l) + 1)

private theorem dyadicCutoff_le_index (j l : ℕ) : dyadicCutoff j ≤ dyadicIndex j l := by
  have hp : 0 < (2 : ℕ) ^ j := by positivity
  have hm := Nat.mul_le_mul_right (2 * (dyadicCutoff j + l) + 1) (show 1 ≤ 2 ^ j by omega)
  unfold dyadicIndex
  omega

private theorem dyadicIndex_min (j l : ℕ) : j + 1 ≤ dyadicIndex j l := by
  have h := dyadicCutoff_le_index j l
  unfold dyadicCutoff at h
  omega

private theorem twoPow_mul_odd_exp_eq (a b u v : ℕ)
    (h : 2 ^ a * (2 * u + 1) = 2 ^ b * (2 * v + 1)) : a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at h
      omega
  | succ a ih =>
    cases b with
    | zero =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at h
      omega
    | succ b =>
      simp only [pow_succ', mul_assoc] at h
      exact congrArg Nat.succ (ih b (by omega))

private theorem dyadicIndex_injective :
    Function.Injective (fun p : ℕ × ℕ ↦ dyadicIndex p.1 p.2) := by
  rintro ⟨j, l⟩ ⟨j', l'⟩ h
  change 2 ^ j * (2 * (dyadicCutoff j + l) + 1) =
    2 ^ j' * (2 * (dyadicCutoff j' + l') + 1) at h
  have hj := twoPow_mul_odd_exp_eq j j' _ _ h
  subst j'
  have hp : (2 : ℕ) ^ j ≠ 0 := by positivity
  have hl' := mul_left_cancel₀ hp h
  have hl : l = l' := by omega
  subst l'
  rfl

private theorem dyadicIndex_add (j l d : ℕ) :
    dyadicIndex j (l + d) = dyadicIndex j l + 2 ^ (j + 1) * d := by
  unfold dyadicIndex
  rw [pow_succ]
  ring

private noncomputable def stageDelta (j l : ℕ) : ℝ :=
  productTerm (dyadicIndex j l) (j + 2) - productTerm (dyadicIndex j l) (dyadicIndex j l + 3)

private theorem half_productTerm_le_stageDelta (j l : ℕ) :
    productTerm (dyadicIndex j l) (j + 2) / 2 ≤ stageDelta j l := by
  have hi := dyadicIndex_min j l
  have h := productTerm_le_half (dyadicIndex j l) (j + 2) (dyadicIndex j l + 3)
    (by omega) (by omega)
  unfold stageDelta
  linarith

private theorem stageDelta_pos (j l : ℕ) : 0 < stageDelta j l :=
  (div_pos (productTerm_pos _ _) (by norm_num)).trans_le (half_productTerm_le_stageDelta j l)

private theorem stageDelta_summable (j : ℕ) : Summable (stageDelta j) := by
  have hmajor : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) := by
    have hs := Real.summable_one_div_nat_pow.mpr (show 1 < (2 : ℕ) by decide)
    have hshift : Function.Injective (fun n : ℕ ↦ n + 1) := by
      intro a b hab
      exact Nat.add_right_cancel hab
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using hs.comp_injective hshift
  have hinj : Function.Injective (dyadicIndex j) := by
    intro u v h
    have h' : (j, u) = (j, v) := dyadicIndex_injective h
    exact congrArg Prod.snd h'
  refine Summable.of_nonneg_of_le (fun l ↦ (stageDelta_pos j l).le) ?_
    (hmajor.comp_injective hinj)
  intro l
  exact (sub_le_self _ (productTerm_pos _ _).le).trans (productTerm_bound _ _ (by omega))

private theorem stageDelta_le_tail (j l : ℕ) : stageDelta j l ≤ ∑' k, stageDelta j (l + 1 + k) := by
  let n := dyadicIndex j l
  let K : ℕ := 2 ^ (j + 3)
  let c : ℝ := 1 / (2 * (n : ℝ)) ^ (j + 2) / 2
  have hn : 0 < n := (Nat.zero_lt_succ j).trans_le (dyadicIndex_min j l)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hcut : 2 ^ (j + 1) * K + (j + 2) ≤ n := dyadicCutoff_le_index j l
  have hterm (k : ℕ) (hk : k ∈ Finset.range K) : c ≤ stageDelta j (l + 1 + k) := by
    have hk' : 1 + k ≤ K := by
      have := Finset.mem_range.mp hk
      omega
    have hspacing := Nat.mul_le_mul_left (2 ^ (j + 1)) hk'
    have hnext : dyadicIndex j (l + 1 + k) + (j + 2) ≤ 2 * n := by
      rw [show l + 1 + k = l + (1 + k) by omega, dyadicIndex_add]
      change n + 2 ^ (j + 1) * (1 + k) + (j + 2) ≤ 2 * n
      omega
    have hx : (dyadicIndex j (l + 1 + k) : ℝ) + ((j + 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast hnext
    exact (div_le_div_of_nonneg_right (one_div_pow_le_productTerm _ _ _ hx) (by norm_num)).trans
      (half_productTerm_le_stageDelta j (l + 1 + k))
  have hblock : (K : ℝ) * c = 1 / (n : ℝ) ^ (j + 2) := by
    have hK : (K : ℝ) = (2 : ℝ) ^ (j + 2) * 2 := by
      simpa only [K, Nat.cast_pow, Nat.cast_two] using (pow_succ (2 : ℝ) (j + 2))
    have hp : (2 : ℝ) ^ (j + 2) ≠ 0 := by positivity
    have hq : (n : ℝ) ^ (j + 2) ≠ 0 := (pow_pos hnR _).ne'
    rw [hK]
    dsimp only [c]
    rw [mul_pow]
    field_simp [hp, hq]
  have hshift : Function.Injective (fun k : ℕ ↦ l + 1 + k) := by
    intro a b hab
    exact Nat.add_left_cancel hab
  have hs : Summable (fun k : ℕ ↦ stageDelta j (l + 1 + k)) :=
    (stageDelta_summable j).comp_injective hshift
  calc
    stageDelta j l ≤ productTerm n (j + 2) := sub_le_self _ (productTerm_pos n (n + 3)).le
    _ ≤ 1 / (n : ℝ) ^ (j + 2) := by
      refine (productTerm_le_succ_pow n (j + 2)).trans
        (one_div_le_one_div_of_le (pow_pos hnR _) (pow_le_pow_left₀ hnR.le ?_ _))
      exact le_add_of_nonneg_right zero_le_one
    _ = (K : ℝ) * c := hblock.symm
    _ = ∑ _k ∈ Finset.range K, c := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.range K, stageDelta j (l + 1 + k) := Finset.sum_le_sum hterm
    _ ≤ ∑' k, stageDelta j (l + 1 + k) :=
      hs.sum_le_tsum _ (fun k _ ↦ (stageDelta_pos j (l + 1 + k)).le)

private theorem rational_rising_product_sum :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∃ q : ℚ, risingProductSeries f = (q : ℝ) := by
  classical
  let baseline (n : ℕ) := n + 3
  let total := ∑' m : ℕ, productTerm (m + 1) (baseline (m + 1))
  have hcapacity : 0 < ∑' k, stageDelta 0 k :=
    (stageDelta_pos 0 0).trans_le ((stageDelta_summable 0).le_tsum 0
      fun j _ => (stageDelta_pos 0 j).le)
  obtain ⟨q, hlow, hhigh⟩ := exists_rat_btwn (lt_add_of_pos_right total hcapacity)
  let r : ℝ := (q : ℝ) - total
  have hr : 0 < r := sub_pos.mpr hlow
  have hcap : r ≤ ∑' k, stageDelta 0 k := by
    dsimp [r]
    linarith only [hhigh]
  obtain ⟨chosen, hchosen⟩ := exists_stage_subsums stageDelta stageDelta_summable
    stageDelta_pos stageDelta_le_tail hr hcap
  let Slots := Σ j : ℕ, {l : ℕ // l ∈ chosen j}
  let index (p : Slots) := dyadicIndex p.1 p.2.1
  have hindex : Function.Injective index := by
    intro p p' h
    have hpair : (p.1, p.2.1) = (p'.1, p'.2.1) := dyadicIndex_injective h
    rcases p with ⟨j, l⟩
    rcases p' with ⟨j', l'⟩
    have hj : j = j' := congrArg Prod.fst hpair
    subst j'
    exact congrArg (Sigma.mk j) (Subtype.ext (congrArg Prod.snd hpair))
  let offset (p : Slots) := index p - 1
  have hoffset (p : Slots) : offset p + 1 = index p :=
    Nat.sub_add_cancel (by have h := dyadicIndex_min p.1 p.2.1; dsimp [index]; omega)
  have hoffsetInj : Function.Injective offset := by
    intro a b h
    apply hindex
    rw [← hoffset a, ← hoffset b, h]
  let f (n : ℕ) := if h : n ∈ Set.range index then (Classical.choose h).1 + 2 else baseline n
  have hF (p : Slots) : f (index p) = p.1 + 2 := by
    have hm : index p ∈ Set.range index := ⟨p, rfl⟩
    dsimp only [f]
    rw [dite_eq_left hm]
    exact congrArg (fun a : Slots => a.1 + 2) (hindex (Classical.choose_spec hm))
  have hmin (n : ℕ) : 2 ≤ f n := by
    dsimp only [f]
    split <;> simp [baseline]
  have hf : Tendsto f atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    let small : Finset ℕ := (range a).biUnion (fun j => (chosen j).image (dyadicIndex j))
    filter_upwards [eventually_ge_atTop (max a (small.sup id + 1))] with n hn
    have ha : a ≤ n := (le_max_left _ _).trans hn
    have hb : small.sup id < n := (le_max_right _ _).trans hn
    by_cases hm : n ∈ Set.range index
    · obtain ⟨p, hp⟩ := hm
      have hj : a ≤ p.1 := by
        by_contra! hlt
        have hin : n ∈ small := mem_biUnion.mpr
          ⟨p.1, mem_range.mpr hlt, mem_image.mpr ⟨p.2.1, p.2.2, hp⟩⟩
        have hnle : n ≤ small.sup id := Finset.le_sup (f := id) hin
        exact (not_le_of_gt hb) hnle
      rw [← hp, hF]
      omega
    · dsimp only [f]
      rw [dite_eq_right hm]
      exact ha.trans (Nat.le_add_right n 3)
  have hsbound : Summable (fun m : ℕ => 1 / (((m + 1 : ℕ) : ℝ) + 1) ^ 2) := by
    have hs : Summable (fun m : ℕ => 1 / (m : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by decide)
    have htwo : (1 : ℝ) + 1 = 2 := by norm_num
    simpa [Nat.cast_add, add_assoc, htwo] using (summable_nat_add_iff 2).2 hs
  have hsum (g : ℕ → ℕ) (hg : ∀ m, 2 ≤ g m) :
      Summable (fun m : ℕ => productTerm (m + 1) (g (m + 1))) := by
    apply Summable.of_nonneg_of_le _ _ hsbound
    · intro m
      unfold productTerm
      exact div_nonneg zero_le_one (prod_nonneg fun i _ => Nat.cast_nonneg i)
    · intro m
      exact productTerm_bound (m + 1) (g (m + 1)) (hg (m + 1))
  have hfSum := hsum f hmin
  have hbSum := hsum baseline (fun n => by dsimp [baseline]; omega)
  let diff (m : ℕ) := productTerm (m + 1) (f (m + 1)) -
    productTerm (m + 1) (baseline (m + 1))
  have hdiff : Summable diff := hfSum.sub hbSum
  have hselected (p : Slots) : diff (offset p) = stageDelta p.1 p.2.1 := by
    simp only [diff, hoffset, hF, stageDelta, index, baseline]
  have hsupport : Function.support diff ⊆ Set.range offset := by
    intro m hm
    by_contra hnone
    have hn : m + 1 ∉ Set.range index := by
      rintro ⟨p, hp⟩
      exact hnone ⟨p, by have h := hoffset p; omega⟩
    apply hm
    simp only [diff, f, dite_eq_right hn, sub_self]
  have htotal : (∑' p : Slots, diff (offset p)) = ∑' m, diff m :=
    hoffsetInj.tsum_eq hsupport
  have hflat : Summable (fun p : Slots => diff (offset p)) := hdiff.comp_injective hoffsetInj
  have hrows :
      (fun j : ℕ => ∑' l : {l : ℕ // l ∈ chosen j}, diff (offset ⟨j, l⟩)) =
        fun j : ℕ => ∑ l ∈ chosen j, stageDelta j l := by
    funext j
    rw [← Finset.tsum_subtype (chosen j) (stageDelta j)]
    exact tsum_congr fun l => hselected ⟨j, l⟩
  have hgroup := hflat.hasSum.sigma (fun j => (hflat.sigma_factor j).hasSum)
  rw [hrows, htotal] at hgroup
  have hdiffValue : (∑' m, diff m) = r := tendsto_nhds_unique hgroup.tendsto_sum_nat hchosen
  have hadd : (∑' m, diff m) = (∑' m : ℕ, productTerm (m + 1) (f (m + 1))) - total :=
    hfSum.tsum_sub hbSum
  refine ⟨f, hf, q, ?_⟩
  change (∑' m : ℕ, productTerm (m + 1) (f (m + 1))) = (q : ℝ)
  dsimp [r] at hdiffValue
  linarith only [hdiffValue, hadd]

/--
Resolved false: Crmarić and Kovač showed that for every `α ∈ (0, ∞)` some `f` with `f(n) → ∞` gives
`∑_{n ≥ 1} 1/((n + 1) ⋯ (n + f(n))) = α`; taking `α = 1` gives a rational sum (the non-decreasing
case remains open). erdosproblems.com/270 lists the problem as disproved. Source: T. F. Bloom, Erdős
Problems, Problem #270, https://www.erdosproblems.com/270 (status DISPROVED (LEAN)); P. Erdős and R.
L. Graham, Old and new problems and results in combinatorial number theory (1980), p. 66;
resolution: T. Crmarić and V. Kovač, On the irrationality of certain super-polynomially decaying
series, arXiv:2504.18712 (2025), abstract: negative answer to the Erdős-Graham question;
erdosproblems.com/270: for every α ∈ (0, ∞) some f : ℕ → ℕ with f(n) → ∞ makes the series equal to
α, https://arxiv.org/abs/2504.18712.
-/
theorem risingProductSeriesIrrational_refuted : ¬ risingProductSeriesIrrational := by
  obtain ⟨f, hf, q, hq⟩ := rational_rising_product_sum
  intro h
  exact h f hf ⟨q, hq.symm⟩

end MathlibExt.NumberTheory.RisingProductSeriesIrrationalErdosProblem270Wanted
