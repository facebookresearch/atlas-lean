/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.UniformOn
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Bounds
public import MathlibExt.GameTheory.LoadBalancing
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Real

/-!
# Maximum load of balls into bins

Throw `n` balls independently and uniformly at random into `m` bins. A placement is a function
`f : Fin n → Fin m` (ball `i` lands in bin `f i`), and the uniform law on placements is
`ProbabilityTheory.uniformOn Set.univ`; it is the joint law of any `n` independent uniform
placements (`map_eq_uniformOn`). The load of a bin is the unit-weight case of
`MathlibExt.GameTheory.LoadBalancing.load`, and the maximum load that of `makespan`.

* `load`, `maxLoad`: the load of a bin under a placement and the maximum load over the bins.
* `le_maxLoad_iff`: for `k ≥ 1`, the maximum load is at least `k` exactly when some bin has
  load at least `k`.
* `natCast_load_eq`, `natCast_maxLoad_eq`: the load and the maximum load are the unit-weight
  case of `MathlibExt.GameTheory.LoadBalancing.load` and `makespan`.
* `card_le_load_le`: a fixed bin receives at least `k` balls for at most
  `C(n, k) m ^ (n - k)` placements.
* `uniformOn_le_load_le`: under the uniform law on placements, a fixed bin receives at least
  `k` balls with probability at most `C(n, k) / m ^ k`.
* `uniformOn_exists_le_load_le`: under the uniform law, some bin receives at least `k`
  balls with probability at most `m C(n, k) / m ^ k` (union bound over the bins).
* `measureReal_exists_le_load_le_exp`: for `n` balls in `n` bins, some bin receives at
  least `k` balls with probability at most `n (e / k) ^ k`.
* `measureReal_exists_le_load_le_rpow`: for `n ≥ 3` and `c ≥ 0`, some bin receives at
  least `(c + 2) ln n / ln ln n` balls with probability at most `n ^ (-c)`.
* `exists_eventually_measureReal_exists_le_load_le`: for every `c > 0` there is a constant `C`
  such that, for all sufficiently large `n`, the probability that some bin receives at least
  `C ln n / ln ln n` balls is at most `n ^ (-c)`.
* `eventually_measureReal_lt_maxLoad_le_inv`: Mitzenmacher and Upfal, Lemma 5.1: the maximum load
  exceeds `3 ln n / ln ln n` with probability at most `1 / n` for `n` sufficiently large;
  `measureReal_lt_maxLoad_le_inv` holds for every `n ≥ 3`.
* `map_eq_uniformOn`: the random placement of `n` independent uniform bins has the uniform
  law on placements.
* `measureReal_exists_le_load_le_rpow_of_iIndepFun`: the explicit tail bound for independent
  uniform random placements on any probability space.

## References

* M. Mitzenmacher and E. Upfal, *Probability and Computing*, Cambridge University Press, 2005
  (2nd ed. 2017), Section 5.2, Lemma 5.1.
* A. Gupta, *Advanced Algorithms*, lecture notes for CMU 15-850, Fall 2020, Chapter 10.
-/

@[expose] public section

namespace MathlibExt.Probability.Combinatorics.BallsIntoBins

open Finset MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal

/-- **Load of a bin.** For a placement `f : Fin n → Fin m` of `n` balls into `m` bins, the load of
bin `j` is the number of balls `i` with `f i = j`. -/
def load {n m : ℕ} (f : Fin n → Fin m) (j : Fin m) : ℕ :=
  #{i | f i = j}

/-- **Maximum load.** The largest load of a bin under the placement `f`; it is `0` when there are
no bins. -/
def maxLoad {n m : ℕ} (f : Fin n → Fin m) : ℕ :=
  univ.sup (load f)

/-- For `k ≥ 1`, the maximum load is at least `k` exactly when some bin has load at least `k`. -/
theorem le_maxLoad_iff {n m k : ℕ} (hk : 0 < k) (f : Fin n → Fin m) :
    k ≤ maxLoad f ↔ ∃ j, k ≤ load f j := by
  unfold maxLoad
  rw [Finset.le_sup_iff hk]
  simp

/-- The load of a bin is the load of that machine in the load-balancing model with unit task
weights. -/
theorem natCast_load_eq {n m : ℕ} (f : Fin n → Fin m) (j : Fin m) :
    (load f j : ℝ) = MathlibExt.GameTheory.LoadBalancing.load (fun _ => 1) f j := by
  unfold load MathlibExt.GameTheory.LoadBalancing.load
  simp [Finset.sum_const, nsmul_eq_mul]

/-- With at least one bin, the maximum load is the makespan of the placement with unit task
weights. -/
theorem natCast_maxLoad_eq {n m : ℕ} [NeZero m] (f : Fin n → Fin m) :
    (maxLoad f : ℝ) = MathlibExt.GameTheory.LoadBalancing.makespan (fun _ => 1) f := by
  unfold MathlibExt.GameTheory.LoadBalancing.makespan
  apply le_antisymm
  · rcases eq_zero_or_pos (maxLoad f) with h0 | hpos
    · rw [h0, Nat.cast_zero]
      obtain ⟨j₀⟩ := (inferInstance : Nonempty (Fin m))
      have h2 : load f j₀ ≤ univ.sup (load f) := Finset.le_sup (Finset.mem_univ j₀)
      have h3 : univ.sup (load f) = 0 := h0
      have h1 : load f j₀ = 0 := by omega
      calc (0 : ℝ) = ((load f j₀ : ℕ) : ℝ) := by simp [h1]
        _ = MathlibExt.GameTheory.LoadBalancing.load (fun _ => 1) f j₀ :=
          natCast_load_eq f j₀
        _ ≤ _ := Finset.le_sup' _ (Finset.mem_univ j₀)
    · obtain ⟨j, hj⟩ := (le_maxLoad_iff hpos f).mp le_rfl
      have hj' : load f j ≤ maxLoad f := Finset.le_sup (Finset.mem_univ j)
      have heq : load f j = maxLoad f := le_antisymm hj' hj
      calc ((maxLoad f : ℕ) : ℝ) = ((load f j : ℕ) : ℝ) := by rw [heq]
        _ = MathlibExt.GameTheory.LoadBalancing.load (fun _ => 1) f j :=
          natCast_load_eq f j
        _ ≤ _ := Finset.le_sup' _ (Finset.mem_univ j)
  · refine (Finset.sup'_le_iff _ _).mpr ?_
    intro j _
    rw [← natCast_load_eq f j]
    exact Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ j))

/-- **First-moment count for one bin.** At most `C(n, k) m ^ (n - k)` placements of `n` balls into
`m` bins put at least `k` balls into bin `j`. -/
theorem card_le_load_le (n m k : ℕ) (j : Fin m) :
    #{f : Fin n → Fin m | k ≤ load f j} ≤ n.choose k * m ^ (n - k) := by
  have hcard : #{f : Fin n → Fin m | k ≤ load f j}
      = (univ.filter (fun f : Fin n → Fin m => k ≤ load f j)).card := rfl
  rw [hcard]
  have hsub : univ.filter (fun f : Fin n → Fin m => k ≤ load f j)
      ⊆ (powersetCard k univ).biUnion
        (fun S : Finset (Fin n) =>
          univ.filter (fun f : Fin n → Fin m => ∀ i ∈ S, f i = j)) := by
    intro f hf
    rw [mem_filter] at hf
    obtain ⟨-, hle⟩ := hf
    have hfib : (univ.filter (fun i : Fin n => f i = j)).card = load f j := rfl
    rw [← hfib] at hle
    obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq hle
    simp only [mem_biUnion]
    refine ⟨S, mem_powersetCard.mpr ⟨hSsub.trans (subset_univ _), hScard⟩, ?_⟩
    rw [mem_filter]
    exact ⟨mem_univ f, fun i hi => (mem_filter.mp (hSsub hi)).2⟩
  have hcardB : ∀ S ∈ powersetCard k (univ : Finset (Fin n)),
      (univ.filter (fun f : Fin n → Fin m => ∀ i ∈ S, f i = j)).card
        = m ^ (n - k) := by
    intro S hS
    have hSk : S.card = k := (mem_powersetCard.mp hS).2
    have hsub2 : (univ.filter
        (fun f : Fin n → Fin m => ∀ i ∈ S, f i = j)).card
        = Fintype.card {f : Fin n → Fin m // ∀ i ∈ S, f i = j} :=
      (Fintype.card_subtype _).symm
    have hpi : Fintype.card (↥(Sᶜ) → Fin m) = m ^ (Sᶜ).card := by
      rw [Fintype.card_pi]
      simp [Finset.prod_const, Fintype.card_fin]
    have key : Fintype.card {f : Fin n → Fin m // ∀ i ∈ S, f i = j}
        = Fintype.card (↥(Sᶜ) → Fin m) := Fintype.card_congr
      { toFun := fun f x => f.val x.val
        invFun := fun g =>
          ⟨fun i => if h : i ∈ Sᶜ then g ⟨i, h⟩ else j, fun i hi => by
            have hni : i ∉ Sᶜ := fun h => (mem_compl.mp h) hi
            simp only [dite_eq_right hni]⟩
        left_inv := fun f => by
          apply Subtype.ext
          funext i
          dsimp only
          by_cases hi : i ∈ Sᶜ
          · simp only [dite_eq_left hi]
          · have hiS : i ∈ S := by by_contra hcon; exact hi (mem_compl.mpr hcon)
            simp only [dite_eq_right hi]
            exact (f.property i hiS).symm
        right_inv := fun g => by
          funext x
          obtain ⟨x, hx⟩ := x
          dsimp only
          simp only [dite_eq_left hx] }
    calc (univ.filter (fun f : Fin n → Fin m => ∀ i ∈ S, f i = j)).card
        = Fintype.card {f : Fin n → Fin m // ∀ i ∈ S, f i = j} := hsub2
      _ = Fintype.card (↥(Sᶜ) → Fin m) := key
      _ = m ^ (Sᶜ).card := hpi
      _ = m ^ (n - k) := by rw [card_compl, Fintype.card_fin, hSk]
  calc (univ.filter (fun f : Fin n → Fin m => k ≤ load f j)).card
      ≤ (((powersetCard k univ).biUnion
        (fun S : Finset (Fin n) =>
          univ.filter (fun f : Fin n → Fin m => ∀ i ∈ S, f i = j))).card) :=
        card_le_card hsub
    _ ≤ ∑ S ∈ powersetCard k univ,
        (univ.filter (fun f : Fin n → Fin m => ∀ i ∈ S, f i = j)).card :=
        card_biUnion_le
    _ = ∑ S ∈ powersetCard k univ, m ^ (n - k) :=
        sum_congr rfl (fun S hS => hcardB S hS)
    _ = (powersetCard k univ).card * m ^ (n - k) := by
        rw [sum_const, nsmul_eq_mul, Nat.cast_id]
    _ = n.choose k * m ^ (n - k) := by
        rw [card_powersetCard, card_univ, Fintype.card_fin]

/-- **First-moment bound for one bin.** Under the uniform law on placements of `n` balls into `m`
bins, bin `j` receives at least `k` balls with probability at most `C(n, k) / m ^ k`. -/
theorem uniformOn_le_load_le (n m k : ℕ) (j : Fin m) :
    uniformOn (Set.univ : Set (Fin n → Fin m)) {f | k ≤ load f j} ≤
      n.choose k / (m : ℝ≥0∞) ^ k := by
  have hm : 0 < m := Fin.pos_iff_nonempty.mpr ⟨j⟩
  have htot : Fintype.card (Fin n → Fin m) = m ^ n := by
    rw [Fintype.card_pi]
    simp [Finset.prod_const, Fintype.card_fin]
  have hset : ({f | k ≤ load f j} : Set (Fin n → Fin m))
      = ↑(univ.filter (fun f : Fin n → Fin m => k ≤ load f j)) := by
    ext f
    simp
  rw [← Finset.coe_univ, hset, uniformOn_apply_finset, Finset.univ_inter,
    Finset.card_univ, htot, Nat.cast_pow]
  by_cases hkn : k ≤ n
  · have hle : ((univ.filter (fun f : Fin n → Fin m => k ≤ load f j)).card : ℝ≥0∞)
        ≤ (n.choose k : ℝ≥0∞) * (m : ℝ≥0∞) ^ (n - k) := by
      have h : (#{f : Fin n → Fin m | k ≤ load f j} : ℝ≥0∞)
          ≤ ((n.choose k * m ^ (n - k) : ℕ) : ℝ≥0∞) := by
        exact_mod_cast card_le_load_le n m k j
      rwa [Nat.cast_mul, Nat.cast_pow] at h
    have hmn : (m : ℝ≥0∞) ^ n = (m : ℝ≥0∞) ^ k * (m : ℝ≥0∞) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkn]
    have hm0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast ne_of_gt hm
    have h0 : (m : ℝ≥0∞) ^ (n - k) ≠ 0 := pow_ne_zero _ hm0
    have ht : (m : ℝ≥0∞) ^ (n - k) ≠ ⊤ :=
      ENNReal.pow_ne_top (ENNReal.natCast_ne_top m)
    calc ((univ.filter (fun f : Fin n → Fin m => k ≤ load f j)).card : ℝ≥0∞)
            / (m : ℝ≥0∞) ^ n
        = ((univ.filter (fun f : Fin n → Fin m => k ≤ load f j)).card : ℝ≥0∞)
            / ((m : ℝ≥0∞) ^ k * (m : ℝ≥0∞) ^ (n - k)) := by rw [hmn]
      _ ≤ ((n.choose k : ℝ≥0∞) * (m : ℝ≥0∞) ^ (n - k))
            / ((m : ℝ≥0∞) ^ k * (m : ℝ≥0∞) ^ (n - k)) :=
          ENNReal.div_le_div_right hle _
      _ = (n.choose k : ℝ≥0∞) / (m : ℝ≥0∞) ^ k :=
          ENNReal.mul_div_mul_right _ _ h0 ht
  · push Not at hkn
    have hch : n.choose k = 0 := Nat.choose_eq_zero_of_lt hkn
    have hE : (univ.filter (fun f : Fin n → Fin m => k ≤ load f j)).card = 0 := by
      have h := card_le_load_le n m k j
      have hcard : #{f : Fin n → Fin m | k ≤ load f j}
          = (univ.filter (fun f : Fin n → Fin m => k ≤ load f j)).card := rfl
      rw [hcard, hch, zero_mul] at h
      exact Nat.le_zero.mp h
    rw [hE, Nat.cast_zero, ENNReal.zero_div]
    exact bot_le

/-- **Union bound over the bins.** Under the uniform law on placements of `n` balls into `m` bins,
some bin receives at least `k` balls with probability at most `m C(n, k) / m ^ k`. -/
theorem uniformOn_exists_le_load_le (n m k : ℕ) :
    uniformOn (Set.univ : Set (Fin n → Fin m)) {f | ∃ j, k ≤ load f j} ≤
      m * (n.choose k / (m : ℝ≥0∞) ^ k) := by
  have heq : {f : Fin n → Fin m | ∃ j, k ≤ load f j}
      = ⋃ j, {f : Fin n → Fin m | k ≤ load f j} := by
    ext f
    simp
  rw [heq]
  calc uniformOn (Set.univ : Set (Fin n → Fin m)) (⋃ j, {f | k ≤ load f j})
        ≤ ∑' j, uniformOn (Set.univ : Set (Fin n → Fin m)) {f | k ≤ load f j} :=
        measure_iUnion_le _
      _ ≤ ∑' _ : Fin m, (n.choose k / (m : ℝ≥0∞) ^ k) := by
        apply tsum_le_tsum
        intro j
        exact uniformOn_le_load_le n m k j
      _ = m * (n.choose k / (m : ℝ≥0∞) ^ k) := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]

/-- Elementary factorial lower bound used for the exponential tail bound:
`((k : ℝ) / exp 1) ^ k ≤ (Nat.factorial k : ℝ)` for every natural `k` (at `k = 0` both
sides are `1`). -/
private theorem pow_div_exp_one_le_factorial (k : ℕ) :
    ((k : ℝ) / exp 1) ^ k ≤ (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k IH =>
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    by_cases hk : k = 0
    · subst hk
      simp only [Nat.cast_zero, zero_add, pow_one, one_mul, Nat.factorial_zero,
        Nat.cast_one]
      rw [div_le_one (Real.exp_pos 1)]
      exact Real.one_le_exp zero_le_one
    · have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
      have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkpos
      have hepos : (0 : ℝ) < exp 1 := Real.exp_pos 1
      have hene : (exp 1 : ℝ) ≠ 0 := ne_of_gt hepos
      have hsplit : ((k : ℝ) + 1) / k = 1 / (k : ℝ) + 1 := by
        field_simp
        ring
      have hbase : 1 / (k : ℝ) + 1 ≤ exp (1 / (k : ℝ)) :=
        Real.add_one_le_exp _
      have hpow : (1 / (k : ℝ) + 1) ^ k ≤ (exp (1 / (k : ℝ))) ^ k :=
        pow_le_pow_left₀ (by positivity) hbase k
      have hexp : (exp (1 / (k : ℝ))) ^ k = exp 1 := by
        rw [← Real.exp_nat_mul, mul_one_div_cancel hkne]
      have hstep : (((k : ℝ) + 1) / k) ^ k ≤ exp 1 := by
        rw [hsplit]
        exact hpow.trans_eq hexp
      have hfactor : ((k : ℝ) + 1) / exp 1 =
          (((k : ℝ) + 1) / k) * ((k : ℝ) / exp 1) := by
        field_simp
      have hpowk : (((k : ℝ) + 1) / exp 1) ^ k =
          (((k : ℝ) + 1) / k) ^ k * (((k : ℝ) / exp 1) ^ k) := by
        rw [hfactor, mul_pow]
      have hnonneg : (0 : ℝ) ≤ ((k : ℝ) / exp 1) ^ k := by positivity
      have hA : (((k : ℝ) + 1) / k) ^ k * (((k : ℝ) + 1) / exp 1) ≤
          (k : ℝ) + 1 := by
        calc (((k : ℝ) + 1) / k) ^ k * (((k : ℝ) + 1) / exp 1)
            ≤ exp 1 * (((k : ℝ) + 1) / exp 1) :=
              mul_le_mul_of_nonneg_right hstep (by positivity)
          _ = (k : ℝ) + 1 := by field_simp
      rw [pow_succ, hpowk]
      calc (((k : ℝ) + 1) / k) ^ k * (((k : ℝ) / exp 1) ^ k) *
              (((k : ℝ) + 1) / exp 1)
          = ((((k : ℝ) + 1) / k) ^ k * (((k : ℝ) + 1) / exp 1)) *
              (((k : ℝ) / exp 1) ^ k) := by ring
        _ ≤ ((k : ℝ) + 1) * (((k : ℝ) / exp 1) ^ k) :=
            mul_le_mul_of_nonneg_right hA hnonneg
        _ ≤ ((k : ℝ) + 1) * (k.factorial : ℝ) :=
            mul_le_mul_of_nonneg_left IH (by positivity)

/-- **Exponential form for `n` balls in `n` bins.** Under the uniform law on placements, some
bin receives at least `k` balls with probability at most `n (e / k) ^ k`. -/
theorem measureReal_exists_le_load_le_exp (n k : ℕ) :
    (uniformOn (Set.univ : Set (Fin n → Fin n))).real {f | ∃ j, k ≤ load f j} ≤
      n * (exp 1 / k) ^ k := by
  by_cases hn : n = 0
  · subst hn
    have hev : {f : Fin 0 → Fin 0 | ∃ j, k ≤ load f j} = ∅ := by
      ext f
      simp
    rw [hev, measureReal_empty]
    simp
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have h := uniformOn_exists_le_load_le n n k
    rw [measureReal_def]
    have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast ne_of_gt hnpos
    have hnT : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
    have hpow0 : ((n : ℝ≥0∞) ^ k) ≠ 0 := pow_ne_zero _ hn0
    have hcT : ((n.choose k : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hdivT : ((n.choose k : ℝ≥0∞) / (n : ℝ≥0∞) ^ k) ≠ ⊤ := by
      rw [div_eq_mul_inv]
      exact ENNReal.mul_ne_top hcT (ENNReal.inv_ne_top.mpr hpow0)
    have hRT : ((n : ℝ≥0∞) * ((n.choose k : ℝ≥0∞) / (n : ℝ≥0∞) ^ k)) ≠ ⊤ :=
      ENNReal.mul_ne_top hnT hdivT
    have hLT :
        (uniformOn (Set.univ : Set (Fin n → Fin n)) {f | ∃ j, k ≤ load f j}) ≠ ⊤ :=
      ne_top_of_le_ne_top hRT h
    have hR : ((n : ℝ≥0∞) * ((n.choose k : ℝ≥0∞) / (n : ℝ≥0∞) ^ k)).toReal
        = (n : ℝ) * ((n.choose k : ℝ) / (n : ℝ) ^ k) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, div_eq_mul_inv,
        ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ENNReal.toReal_pow, ENNReal.toReal_natCast, ← div_eq_mul_inv]
    have hle := (ENNReal.toReal_le_toReal hLT hRT).mpr h
    rw [hR] at hle
    refine hle.trans ?_
    by_cases hk : k = 0
    · subst hk
      simp [Nat.choose_zero_right]
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      by_cases hnk : n < k
      · have hch : n.choose k = 0 := Nat.choose_eq_zero_of_lt hnk
        have hzero : (n : ℝ) * ((n.choose k : ℝ) / (n : ℝ) ^ k) = 0 := by
          rw [hch, Nat.cast_zero, zero_div, mul_zero]
        rw [hzero]
        exact mul_nonneg (Nat.cast_nonneg _)
          (pow_nonneg (div_nonneg (Real.exp_pos 1).le (Nat.cast_nonneg _)) k)
      · have hnposR : (0 : ℝ) < n := by exact_mod_cast hnpos
        have hnkR : (0 : ℝ) < (n : ℝ) ^ k := pow_pos hnposR k
        have hN0 : (n : ℝ) ^ k ≠ 0 := hnkR.ne'
        have hchoose : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) :=
          Nat.choose_le_pow_div k n
        have hle1 : (n.choose k : ℝ) / (n : ℝ) ^ k
            ≤ ((n : ℝ) ^ k / (k.factorial : ℝ)) / (n : ℝ) ^ k := by
          rw [div_le_iff₀ hnkR, div_mul_cancel₀ _ hN0]
          exact hchoose
        have hcancel : ((n : ℝ) ^ k / (k.factorial : ℝ)) / (n : ℝ) ^ k
            = 1 / (k.factorial : ℝ) := by
          rw [div_eq_mul_inv, div_mul_eq_mul_div, mul_inv_cancel₀ hN0]
        have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
        have hhelp := pow_div_exp_one_le_factorial k
        have hpowpos : (0 : ℝ) < ((k : ℝ) / exp 1) ^ k :=
          pow_pos (div_pos hkR (Real.exp_pos 1)) k
        have hrec := one_div_le_one_div_of_le hpowpos hhelp
        have heq : (1 : ℝ) / (((k : ℝ) / exp 1) ^ k) = (exp 1 / k) ^ k := by
          rw [div_pow, div_pow, one_div_div]
        rw [heq] at hrec
        calc (n : ℝ) * ((n.choose k : ℝ) / (n : ℝ) ^ k)
            ≤ (n : ℝ) * (((n : ℝ) ^ k / (k.factorial : ℝ)) / (n : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_left hle1 (Nat.cast_nonneg _)
          _ = (n : ℝ) * (1 / (k.factorial : ℝ)) := by rw [hcancel]
          _ ≤ (n : ℝ) * (exp 1 / k) ^ k :=
              mul_le_mul_of_nonneg_left hrec (Nat.cast_nonneg _)

/-- Key analytic estimate for the explicit tail bound: once the integer threshold `k` reaches
`(c + 2) * log n / log (log n)`, the exponential form bound is at most `n ^ (-c)`. -/
private theorem rpow_key {n : ℕ} (hn : 3 ≤ n) {c : ℝ} (hc : 0 ≤ c) {k : ℕ}
    (hk : (c + 2) * log n / log (log n) ≤ (k : ℝ)) :
    (n : ℝ) * (exp 1 / (k : ℝ)) ^ k ≤ (n : ℝ) ^ (-c) := by
  set L : ℝ := log n with hL
  set l : ℝ := log L with hldef
  set a : ℝ := c + 2 with hadef
  set T : ℝ := a * L / l with hT
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hexp : exp 1 < (3 : ℝ) := Real.exp_one_lt_three
  have hL1 : (1 : ℝ) < L := by
    have h : log (exp 1) < log (n : ℝ) :=
      Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le hexp hnR)
    rw [Real.log_exp] at h
    rwa [← hL] at h
  have hLpos : (0 : ℝ) < L := by linarith
  have hlpos : (0 : ℝ) < l := by
    rw [hldef]
    exact Real.log_pos hL1
  have ha2 : (2 : ℝ) ≤ a := by
    rw [hadef]
    linarith
  have hapos : (0 : ℝ) < a := by linarith
  have hTpos : (0 : ℝ) < T := by
    rw [hT]
    exact div_pos (mul_pos hapos hLpos) hlpos
  have hkRpos : (0 : ℝ) < k := lt_of_lt_of_le hTpos hk
  have hlogT : log T = log a + l - log l := by
    rw [hT, Real.log_div (ne_of_gt (mul_pos hapos hLpos)) (ne_of_gt hlpos),
      Real.log_mul (ne_of_gt hapos) (ne_of_gt hLpos), ← hldef]
  have hlogT1 : (0 : ℝ) ≤ log T - 1 := by
    have h1 : log l ≤ l - 1 := Real.log_le_sub_one_of_pos hlpos
    have h2 : (0 : ℝ) < log a := Real.log_pos (by linarith)
    linarith
  have hlogmono : log T ≤ log k := Real.log_le_log hTpos hk
  have hstep1 : T * (log T - 1) ≤ (k : ℝ) * (log k - 1) := by
    have h2 : log T - 1 ≤ log (k : ℝ) - 1 := by linarith
    have hd0 : (0 : ℝ) ≤ log (k : ℝ) - 1 := by linarith
    exact mul_le_mul_of_nonneg hk h2 (le_of_lt hTpos) hd0
  have hstep2 : (a - 1) * L ≤ T * (log T - 1) := by
    have hlne : l ≠ 0 := ne_of_gt hlpos
    have hane : a ≠ 0 := ne_of_gt hapos
    have hTl : T * l = a * L := by rw [hT, div_mul_cancel₀ _ hlne]
    have hlogla : log (l / a) = log l - log a :=
      Real.log_div (ne_of_gt hlpos) (ne_of_gt hapos)
    have hlogt : log (l / a) ≤ l / a - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hlpos hapos)
    have heq : (a * L) * (log a + l - log l - 1) - (a - 1) * L * l =
        L * (a * (l / a - 1 - log (l / a))) := by
      rw [hlogla]
      field_simp
      ring
    have hnn : (0 : ℝ) ≤ L * (a * (l / a - 1 - log (l / a))) :=
      mul_nonneg (le_of_lt hLpos)
        (mul_nonneg (le_of_lt hapos) (sub_nonneg.mpr hlogt))
    refine (mul_le_mul_iff_left₀ hlpos).mp ?_
    have hRHS : T * (log T - 1) * l = (a * L) * (log T - 1) := by
      linear_combination (log T - 1) * hTl
    rw [hRHS, hlogT]
    apply sub_nonneg.mp
    rw [heq]
    exact hnn
  have hheart : (c + 1) * L ≤ (k : ℝ) * (log k - 1) := by
    have ha1 : (c + 1 : ℝ) * L = (a - 1) * L := by
      rw [hadef]
      ring
    rw [ha1]
    exact le_trans hstep2 hstep1
  have hnRpos : (0 : ℝ) < n := by linarith
  have hepos : (0 : ℝ) < exp 1 := Real.exp_pos 1
  have hdivpos : (0 : ℝ) < exp 1 / (k : ℝ) := div_pos hepos hkRpos
  have hLHSpos : (0 : ℝ) < (n : ℝ) * (exp 1 / (k : ℝ)) ^ k :=
    mul_pos hnRpos (pow_pos hdivpos k)
  have hRHSpos : (0 : ℝ) < (n : ℝ) ^ (-c) := Real.rpow_pos_of_pos hnRpos _
  have hlogLHS :
      log ((n : ℝ) * (exp 1 / (k : ℝ)) ^ k) = L + (k : ℝ) * (1 - log k) := by
    rw [Real.log_mul (ne_of_gt hnRpos) (ne_of_gt (pow_pos hdivpos k)),
      Real.log_pow, Real.log_div (ne_of_gt hepos) (ne_of_gt hkRpos),
      Real.log_exp, ← hL]
  have hlogRHS : log ((n : ℝ) ^ (-c)) = -c * L := by
    rw [Real.log_rpow hnRpos _, ← hL]
  have hle : log ((n : ℝ) * (exp 1 / (k : ℝ)) ^ k) ≤ log ((n : ℝ) ^ (-c)) := by
    rw [hlogLHS, hlogRHS]
    linear_combination hheart
  exact (Real.log_le_log_iff hLHSpos hRHSpos).mp hle

/-- **Explicit maximum-load tail.** For `n ≥ 3` balls in `n` bins and `c ≥ 0`, under the uniform
law on placements, some bin receives at least `(c + 2) ln n / ln ln n` balls with probability at
most `n ^ (-c)`. -/
theorem measureReal_exists_le_load_le_rpow {n : ℕ} (hn : 3 ≤ n) {c : ℝ} (hc : 0 ≤ c) :
    (uniformOn (Set.univ : Set (Fin n → Fin n))).real
        {f | ∃ j, (c + 2) * log n / log (log n) ≤ load f j} ≤ (n : ℝ) ^ (-c) := by
  set T : ℝ := (c + 2) * log n / log (log n) with hT
  set k : ℕ := ⌈T⌉₊ with hk
  have hkT : (c + 2) * log (n : ℝ) / log (log (n : ℝ)) ≤ (k : ℝ) := by
    rw [← hT, hk]
    exact Nat.le_ceil _
  have hsub : {f : Fin n → Fin n | ∃ j, T ≤ load f j} ⊆ {f | ∃ j, k ≤ load f j} := by
    intro f hf
    obtain ⟨j, hj⟩ := hf
    exact ⟨j, Nat.ceil_le.mpr hj⟩
  have hnpos : 0 < n := by omega
  have h := uniformOn_exists_le_load_le n n k
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast ne_of_gt hnpos
  have hnT : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  have hpow0 : ((n : ℝ≥0∞) ^ k) ≠ 0 := pow_ne_zero _ hn0
  have hcT : ((n.choose k : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hdivT : ((n.choose k : ℝ≥0∞) / (n : ℝ≥0∞) ^ k) ≠ ⊤ := by
    rw [div_eq_mul_inv]
    exact ENNReal.mul_ne_top hcT (ENNReal.inv_ne_top.mpr hpow0)
  have hRT : ((n : ℝ≥0∞) * ((n.choose k : ℝ≥0∞) / (n : ℝ≥0∞) ^ k)) ≠ ⊤ :=
    ENNReal.mul_ne_top hnT hdivT
  have hfin : (uniformOn (Set.univ : Set (Fin n → Fin n))) {f | ∃ j, k ≤ load f j} ≠ ⊤ :=
    ne_top_of_le_ne_top hRT h
  calc (uniformOn (Set.univ : Set (Fin n → Fin n))).real {f | ∃ j, T ≤ load f j}
        ≤ (uniformOn (Set.univ : Set (Fin n → Fin n))).real {f | ∃ j, k ≤ load f j} :=
          measureReal_mono hsub hfin
      _ ≤ (n : ℝ) * (exp 1 / (k : ℝ)) ^ k := measureReal_exists_le_load_le_exp n k
      _ ≤ (n : ℝ) ^ (-c) := rpow_key hn hc hkT

/-- **Maximum load of balls into bins.** Throw `n` balls independently and uniformly at random
into `n` bins. For every `c > 0` there is a constant `C` such that, for all sufficiently large `n`,
the probability that some bin receives at least `C ln n / ln ln n` balls is at most `n ^ (-c)`. -/
theorem exists_eventually_measureReal_exists_le_load_le {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, (uniformOn (Set.univ : Set (Fin n → Fin n))).real
        {f | ∃ j, C * log n / log (log n) ≤ load f j} ≤ (n : ℝ) ^ (-c) := by
  exact ⟨c + 2, eventually_atTop.mpr ⟨3, fun n hn =>
    measureReal_exists_le_load_le_rpow hn hc.le⟩⟩

/-- For `n ≥ 3` balls in `n` bins, under the uniform law on placements, the maximum load exceeds
`3 ln n / ln ln n` with probability at most `1 / n`. -/
theorem measureReal_lt_maxLoad_le_inv {n : ℕ} (hn : 3 ≤ n) :
    (uniformOn (Set.univ : Set (Fin n → Fin n))).real
        {f | 3 * log n / log (log n) < maxLoad f} ≤ 1 / n := by
  set T : ℝ := 3 * log n / log (log n) with hT
  set k : ℕ := ⌈T⌉₊ with hk
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < n := by omega
  have hnRpos : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hexp : exp 1 < (3 : ℝ) := Real.exp_one_lt_three
  have hL1 : (1 : ℝ) < log n := by
    have h : log (exp 1) < log (n : ℝ) :=
      Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le hexp hnR)
    rwa [Real.log_exp] at h
  have hLnpos : (0 : ℝ) < log (n : ℝ) := by linarith
  have hlpos : (0 : ℝ) < log (log n) := Real.log_pos hL1
  have hTpos : (0 : ℝ) < T := by
    rw [hT]
    exact div_pos (mul_pos (by norm_num) hLnpos) hlpos
  have hkpos : 0 < k := Nat.ceil_pos.mpr hTpos
  have h12 : ((1 : ℝ) + 2) * log n / log (log n) = T := by
    rw [hT, show ((1 : ℝ) + 2) = 3 by norm_num]
  have hsub : {f : Fin n → Fin n | T < maxLoad f} ⊆
      {f | ∃ j, ((1 : ℝ) + 2) * log n / log (log n) ≤ load f j} := by
    intro f hf
    have hkle : k ≤ maxLoad f := Nat.ceil_le.mpr (le_of_lt hf)
    obtain ⟨j, hj⟩ := (le_maxLoad_iff hkpos f).mp hkle
    have hTk : T ≤ (k : ℝ) := Nat.le_ceil T
    refine ⟨j, ?_⟩
    rw [h12]
    exact le_trans hTk (Nat.cast_le.mpr hj)
  have hsub2 : {f : Fin n → Fin n | ∃ j, ((1 : ℝ) + 2) * log n / log (log n) ≤
      load f j} ⊆ {f | ∃ j, k ≤ load f j} := by
    intro f hf
    obtain ⟨j, hj⟩ := hf
    refine ⟨j, Nat.ceil_le.mpr ?_⟩
    rw [← h12]
    exact hj
  have hub := uniformOn_exists_le_load_le n n k
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast ne_of_gt hnpos
  have hnT : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  have hpow0 : ((n : ℝ≥0∞) ^ k) ≠ 0 := pow_ne_zero _ hn0
  have hcT : ((n.choose k : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hdivT : ((n.choose k : ℝ≥0∞) / (n : ℝ≥0∞) ^ k) ≠ ⊤ := by
    rw [div_eq_mul_inv]
    exact ENNReal.mul_ne_top hcT (ENNReal.inv_ne_top.mpr hpow0)
  have hRT : ((n : ℝ≥0∞) * ((n.choose k : ℝ≥0∞) / (n : ℝ≥0∞) ^ k)) ≠ ⊤ :=
    ENNReal.mul_ne_top hnT hdivT
  have hfinK : (uniformOn (Set.univ : Set (Fin n → Fin n)))
      {f | ∃ j, k ≤ load f j} ≠ ⊤ :=
    ne_top_of_le_ne_top hRT hub
  have hfin : (uniformOn (Set.univ : Set (Fin n → Fin n)))
      {f | ∃ j, ((1 : ℝ) + 2) * log n / log (log n) ≤ load f j} ≠ ⊤ :=
    ne_top_of_le_ne_top hfinK (measure_mono hsub2)
  have hkey := measureReal_exists_le_load_le_rpow hn (c := (1 : ℝ)) zero_le_one
  have hrpow : (n : ℝ) ^ (-1 : ℝ) = 1 / n := by
    rw [Real.rpow_neg_one, one_div]
  calc (uniformOn (Set.univ : Set (Fin n → Fin n))).real {f | T < maxLoad f}
        ≤ (uniformOn (Set.univ : Set (Fin n → Fin n))).real
          {f | ∃ j, ((1 : ℝ) + 2) * log n / log (log n) ≤ load f j} :=
          measureReal_mono hsub hfin
      _ ≤ (n : ℝ) ^ (-1 : ℝ) := hkey
      _ = 1 / n := hrpow

/-- **Mitzenmacher and Upfal, Lemma 5.1.** When `n` balls are thrown independently and uniformly at
random into `n` bins, the probability that the maximum load is more than `3 ln n / ln ln n` is at
most `1 / n` for `n` sufficiently large. -/
theorem eventually_measureReal_lt_maxLoad_le_inv :
    ∀ᶠ n : ℕ in atTop, (uniformOn (Set.univ : Set (Fin n → Fin n))).real
        {f | 3 * log n / log (log n) < maxLoad f} ≤ 1 / n := by
  exact eventually_atTop.mpr ⟨3, fun n hn => measureReal_lt_maxLoad_le_inv hn⟩

/-- **Independent uniform placements.** If the bins `X i` of the `n` balls are independent random
variables, each uniform on `Fin m`, then the random placement `ω ↦ (i ↦ X i ω)` has the uniform
law on `Fin n → Fin m`. -/
theorem map_eq_uniformOn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n m : ℕ} {X : Fin n → Ω → Fin m} (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ)
    (hunif : ∀ i, μ.map (X i) = uniformOn Set.univ) :
    μ.map (fun ω i => X i ω) = uniformOn Set.univ := by
  rw [iIndepFun.map_fun_eq_pi_map hX hind]
  simp only [hunif]
  rw [← uniformOn_pi, Set.pi_univ]

/-- **Explicit maximum-load tail for independent uniform placements.** If `n ≥ 3` balls land in
independent bins `X i`, each uniform on `Fin n`, then for `c ≥ 0` some bin receives at least
`(c + 2) ln n / ln ln n` balls with probability at most `n ^ (-c)`. -/
theorem measureReal_exists_le_load_le_rpow_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → Fin n}
    (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ)
    (hunif : ∀ i, μ.map (X i) = uniformOn Set.univ) (hn : 3 ≤ n) {c : ℝ} (hc : 0 ≤ c) :
    μ.real {ω | ∃ j, (c + 2) * log n / log (log n) ≤ load (fun i => X i ω) j} ≤
      (n : ℝ) ^ (-c) := by
  have hP : AEMeasurable (fun ω i => X i ω) μ := .of_eval hX
  have hmeas : MeasurableSet
      {f : Fin n → Fin n | ∃ j, (c + 2) * log n / log (log n) ≤ load f j} :=
    (Set.to_countable _).measurableSet
  have heq : {ω | ∃ j, (c + 2) * log n / log (log n) ≤ load (fun i => X i ω) j} =
      (fun ω i => X i ω) ⁻¹' {f | ∃ j, (c + 2) * log n / log (log n) ≤ load f j} := rfl
  rw [heq, ← map_measureReal_apply_of_aemeasurable hP hmeas,
    map_eq_uniformOn hX hind hunif]
  exact measureReal_exists_le_load_le_rpow hn hc

end MathlibExt.Probability.Combinatorics.BallsIntoBins
