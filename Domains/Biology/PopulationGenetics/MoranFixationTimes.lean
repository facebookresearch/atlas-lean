/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Moran
public import MathlibExt.Probability.MarkovChain.BirthDeathAbsorption
public import MathlibExt.Analysis.SpecificLimits.GeometricReciprocalSums
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Mean fixation times of the Moran process with constant fitness

In the Moran process with `N` individuals of two types, A with fitness `r > 0` and B with fitness
`1` (`MathlibExt.Biology.PopulationGenetics.Moran`), the number of A individuals is a birth–death
chain on `{0, …, N}` with absorbing endpoints. This file studies, from `i` individuals of type A,

* the mean absorption time `t_i` (`meanAbsorptionTime`);
* the mean absorption times `t^N_i` and `t^0_i` conditioned on absorption at `N` (fixation of A),
  respectively at `0` (fixation of B) (`meanFixationTimeA`, `meanFixationTimeB`),

defined from the `t`-step transition probabilities by tail sums
(`StochasticMatrix.meanAbsorptionTime`, `StochasticMatrix.condMeanAbsorptionTime`). It identifies
them with potentials of the birth–death chain (`MathlibExt.Probability.BirthDeathChain`), derives
exact finite sums for them, and their large-`N` asymptotics, following R. A. Pires and
A. G. M. Neves (2024). The main theorem `moran_meanFixationTime_asymptotics` gathers:

* the symmetry `t^N_1 = t^0_{N-1}` of the conditional fixation time `t_fix` of a single mutant;
* the expansions of `t_fix` (`r ≠ 1`) and of `t_1` (`r > 1` and `0 < r < 1`) up to `O(1 / N)`;
* for `r > 1` and a fixed fraction `x = a / b` of type A individuals, `N = m b`, the expansions of
  `t^N_{N x}`, `t^0_{N x}` and `t_{N x}` up to `O(1 / m)`;
* the exchange of the two types, which turns the process with fitness `r` into the one with
  fitness `1 / r` and reverses the states;
* the neutral expansion `t^N_{N x} = -(1 - x) log (1 - x) / x · N² - N / 2 + O(1)`.

The constant terms of `t_fix` and of `t_1` for `r > 1` are `-((r + 1) / (r - 1))² / 2` and
`-(1 + r²) / (2 r (r - 1))`; Theorems 1 and 2 of arXiv:2212.14748v2 print them with a plus sign.

## Main results

* `meanFixationTimeA_eq`, `meanFixationTimeB_eq`, `meanAbsorptionTime_eq`: exact finite sums.
* `moran_meanFixationTime_asymptotics`: the main theorem.

## References

* R. A. Pires and A. G. M. Neves, *Asymptotic behavior of mean fixation times in the Moran process
  with frequency-independent fitnesses*, J. Math. Biol. 88 (2024), 12; arXiv:2212.14748v2.
* C. Taylor, Y. Iwasa and M. A. Nowak, *A symmetry of fixation times in evolutionary dynamics*,
  J. Theor. Biol. 243 (2006), 245–251.
-/

@[expose] public section

open Real Filter Finset Asymptotics
open scoped Topology

namespace Domains.Biology.PopulationGenetics.MoranFixationTimes

open MathlibExt.Biology.PopulationGenetics.Moran
open MathlibExt.Probability.BirthDeathChain

/-- **Mean absorption time of the Moran process.** For `N` individuals, relative fitness `r > 0`
of type A and `0 ≤ i ≤ N` individuals of type A, the mean number of steps `t_i` until one type is
fixed, defined as the mean absorption time `StochasticMatrix.meanAbsorptionTime` of the Moran
chain `moranMatrix N hr` from `i`, the tail sum `∑_{t ≥ 0} (1 - P^t(i, 0) - P^t(i, N))` of its
`t`-step transition probabilities; an index `i > N` is read as `N`. -/
noncomputable def meanAbsorptionTime (N : ℕ) {r : ℝ} (hr : 0 < r) (i : ℕ) : ℝ :=
  (moranMatrix N hr).meanAbsorptionTime ⟨min i N, Nat.lt_succ_of_le (min_le_right i N)⟩

/-- **Mean conditional fixation time of type A.** For `N` individuals, relative fitness `r > 0` of
type A and `0 < i ≤ N` individuals of type A, the mean number of steps `t^N_i` until fixation
conditioned on fixation of A, defined as the mean conditional absorption time
`StochasticMatrix.condMeanAbsorptionTime` of the Moran chain `moranMatrix N hr` from `i` at the
state `N`, the tail sum `∑_{t ≥ 0} (1 - P^t(i, N) / π)` with `π = lim_t P^t(i, N)`; an index
`i > N` is read as `N`, and at `i = 0`, where A is never fixed, the value is a junk value. -/
noncomputable def meanFixationTimeA (N : ℕ) {r : ℝ} (hr : 0 < r) (i : ℕ) : ℝ :=
  (moranMatrix N hr).condMeanAbsorptionTime ⟨min i N, Nat.lt_succ_of_le (min_le_right i N)⟩
    (Fin.last N)

/-- **Mean conditional fixation time of type B.** For `N` individuals, relative fitness `r > 0` of
type A and `0 ≤ i < N` individuals of type A, the mean number of steps `t^0_i` until fixation
conditioned on fixation of B (absorption at `0`), defined as the mean conditional absorption time
`StochasticMatrix.condMeanAbsorptionTime` of the Moran chain `moranMatrix N hr` from `i` at the
state `0`, the tail sum `∑_{t ≥ 0} (1 - P^t(i, 0) / π)` with `π = lim_t P^t(i, 0)`; an index
`i > N` is read as `N`, and at `i = N`, where B is never fixed, the value is a junk value. -/
noncomputable def meanFixationTimeB (N : ℕ) {r : ℝ} (hr : 0 < r) (i : ℕ) : ℝ :=
  (moranMatrix N hr).condMeanAbsorptionTime ⟨min i N, Nat.lt_succ_of_le (min_le_right i N)⟩ 0

/-! ### The Moran chain as a birth–death chain -/

-- The up-step probability is positive at the interior states.
theorem moranUp_pos {r : ℝ} (hr : 0 < r) {N m : ℕ} (hm0 : 0 < m) (hmN : m < N) :
    0 < moranUp r N m := by
  have h1 : (0 : ℝ) < m := by exact_mod_cast hm0
  have h2 : (m : ℝ) < N := by exact_mod_cast hmN
  have h3 : 0 < (N : ℝ) - m := by linarith
  have h4 : (0 : ℝ) < N := by linarith
  unfold moranUp
  positivity

-- The down-step probability is positive at the interior states.
theorem moranDown_pos {r : ℝ} (hr : 0 < r) {N m : ℕ} (hm0 : 0 < m) (hmN : m < N) :
    0 < moranDown r N m := by
  have h1 : (0 : ℝ) < m := by exact_mod_cast hm0
  have h2 : (m : ℝ) < N := by exact_mod_cast hmN
  have h3 : 0 < (N : ℝ) - m := by linarith
  have h4 : (0 : ℝ) < N := by linarith
  unfold moranDown
  positivity

-- The Moran chain is an absorbing birth–death chain.
theorem isAbsorbingBirthDeath {r : ℝ} (hr : 0 < r) {N : ℕ} (hN : N ≠ 0) :
    IsAbsorbingBirthDeath (moranMatrix N hr) (moranUp r N) (moranDown r N) where
  prob_eq := rfl
  pos m hm0 hmN := ⟨moranUp_pos hr hm0 hmN, moranDown_pos hr hm0 hmN⟩
  a_zero := by simp [moranUp]
  b_zero := moranDown_zero r N
  a_last := moranUp_last r N
  b_last := by simp [moranDown]
  absorption i := by
    have h := (tendsto_matPow_moranMatrix_zero hr hN i).add
      (tendsto_matPow_moranMatrix_last hr hN i)
    simpa using h

-- The ratio products of the Moran chain: `ρ k = r⁻¹ ^ k` for `k < N`.
theorem rho_eq {r : ℝ} (hr : 0 < r) {N k : ℕ} (hk : k < N) :
    rho (moranUp r N) (moranDown r N) k = r⁻¹ ^ k := by
  induction k with
  | zero => simp [rho_zero]
  | succ k ih =>
    rw [rho_succ, ih (by omega), pow_succ]
    congr 1
    have hb := moranDown_pos hr (m := k + 1) (by omega) hk
    rw [← mul_moranDown]
    field_simp

-- The scale function of the Moran chain for `r ≠ 1`: `S i = (1 - q ^ i) / (1 - q)`, `q = r⁻¹`.
theorem scale_eq {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) {N i : ℕ} (hi : i ≤ N) :
    scale (moranUp r N) (moranDown r N) i = (1 - r⁻¹ ^ i) / (1 - r⁻¹) := by
  unfold scale
  rw [sum_congr rfl fun k hk => rho_eq hr (by simp at hk; omega)]
  have hq : r⁻¹ ≠ 1 := by rwa [Ne, inv_eq_one]
  rw [geom_sum_eq hq, ← neg_div_neg_eq]
  congr 1 <;> ring

-- The scale function of the neutral Moran chain: `S i = i`.
theorem scale_eq_of_one {N i : ℕ} (hi : i ≤ N) :
    scale (moranUp 1 N) (moranDown 1 N) i = i := by
  unfold scale
  rw [sum_congr rfl fun k hk => rho_eq one_pos (by simp at hk; omega)]
  simp

/-! ### Exchanging the two types -/

-- With fitness `1 / r`, the up-step probability from `N - i` is the down-step probability from
-- `i` with fitness `r`.
theorem moranUp_inv_sub {r : ℝ} (hr : 0 < r) {N i : ℕ} (hi : i ≤ N) :
    moranUp r⁻¹ N (N - i) = moranDown r N i := by
  unfold moranUp moranDown
  rw [Nat.cast_sub hi, show (N : ℝ) - (N - i) = i by ring]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hiN : (i : ℝ) ≤ N := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
  rcases eq_or_lt_of_le hiN with h | h
  · rw [h]; simp
  have hd1 : r * i + (N - i) ≠ 0 := by nlinarith
  have hd2 : r⁻¹ * (N - i) + i ≠ 0 := by
    have : 0 < r⁻¹ := inv_pos.2 hr
    have : 0 < r⁻¹ * (N - i) := mul_pos this (by linarith)
    linarith
  rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff (mul_ne_zero hd2 hN'.ne')
    (mul_ne_zero hd1 hN'.ne')]
  field_simp
  ring

-- With fitness `1 / r`, the down-step probability from `N - i` is the up-step probability from
-- `i` with fitness `r`.
theorem moranDown_inv_sub {r : ℝ} (hr : 0 < r) {N i : ℕ} (hi : i ≤ N) :
    moranDown r⁻¹ N (N - i) = moranUp r N i := by
  unfold moranUp moranDown
  rw [Nat.cast_sub hi, show (N : ℝ) - (N - i) = i by ring]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hiN : (i : ℝ) ≤ N := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
  rcases eq_or_lt_of_le hi0 with h | h
  · rw [← h]; simp
  have hd1 : r * i + (N - i) ≠ 0 := by nlinarith
  have hd2 : r⁻¹ * (N - i) + i ≠ 0 := by
    have : 0 < r⁻¹ := inv_pos.2 hr
    have : 0 ≤ r⁻¹ * (N - i) := mul_nonneg this.le (by linarith)
    linarith
  rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff (mul_ne_zero hd2 hN'.ne')
    (mul_ne_zero hd1 hN'.ne')]
  field_simp
  ring

-- The Moran chain with fitness `1 / r` is the mirror image of the one with fitness `r`.
theorem moranProb_inv_rev {r : ℝ} (hr : 0 < r) {N : ℕ} (i j : Fin (N + 1)) :
    moranProb r⁻¹ N (Fin.rev i) (Fin.rev j) = moranProb r N i j := by
  have hi : (i : ℕ) ≤ N := Nat.lt_succ_iff.1 i.2
  have hj : (j : ℕ) ≤ N := Nat.lt_succ_iff.1 j.2
  have hri : ((Fin.rev i : Fin (N + 1)) : ℕ) = N - i := by simp [Fin.val_rev]
  have hrj : ((Fin.rev j : Fin (N + 1)) : ℕ) = N - j := by simp [Fin.val_rev]
  unfold moranProb
  rw [hri, hrj, moranUp_inv_sub hr hi, moranDown_inv_sub hr hi]
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | ring

-- `Fin.rev` of a state of the Moran chain.
theorem rev_mk_min {N i : ℕ} (hi : i ≤ N) :
    Fin.rev (⟨min i N, Nat.lt_succ_of_le (min_le_right i N)⟩ : Fin (N + 1)) =
      ⟨min (N - i) N, Nat.lt_succ_of_le (min_le_right (N - i) N)⟩ := by
  ext
  simp [Fin.val_rev]
  omega

-- **Exchanging the types in conditional fixation times.** For `N` individuals, relative fitness
-- `r > 0` of type A and `0 ≤ i ≤ N`, the mean fixation time `t^N_i` of type A conditioned on its
-- fixation equals the mean fixation time `t^0_{N-i}` of type B conditioned on its fixation in the
-- process where type A has fitness `1 / r`.
theorem meanFixationTimeA_eq_meanFixationTimeB_rev {r : ℝ} (hr : 0 < r) {N i : ℕ} (hi : i ≤ N) :
    meanFixationTimeA N hr i = meanFixationTimeB N (inv_pos.2 hr) (N - i) := by
  unfold meanFixationTimeA meanFixationTimeB
  rw [← rev_mk_min hi, ← Fin.rev_last]
  exact (StochasticMatrix.condMeanAbsorptionTime_rev (moranProb_inv_rev hr) _ _).symm

-- **Exchanging the types in mean absorption times.** For `N` individuals, relative fitness
-- `r > 0` of type A and `0 ≤ i ≤ N`, the mean absorption time `t_i` equals the mean absorption time
-- `t_{N-i}` of the process where type A has fitness `1 / r`.
theorem meanAbsorptionTime_eq_rev {r : ℝ} (hr : 0 < r) {N i : ℕ} (hi : i ≤ N) :
    meanAbsorptionTime N hr i = meanAbsorptionTime N (inv_pos.2 hr) (N - i) := by
  unfold meanAbsorptionTime
  rw [← rev_mk_min hi]
  exact (StochasticMatrix.meanAbsorptionTime_rev (moranProb_inv_rev hr) _).symm

-- **Exchanging the types, conditioned on fixation of B.** For `N` individuals, relative fitness
-- `r > 0` of type A and `0 ≤ i ≤ N`, `t^0_i` equals `t^N_{N-i}` in the process where type A has
-- fitness `1 / r`.
theorem meanFixationTimeB_eq_meanFixationTimeA_rev {r : ℝ} (hr : 0 < r) {N i : ℕ}
    (hi : i ≤ N) :
    meanFixationTimeB N hr i = meanFixationTimeA N (inv_pos.2 hr) (N - i) := by
  have h := meanFixationTimeA_eq_meanFixationTimeB_rev (inv_pos.2 hr) (Nat.sub_le N i)
  rw [Nat.sub_sub_self hi] at h
  simpa [inv_inv] using h.symm

/-! ### Exact formulas -/

-- The states `1` and `N - 1` of the Moran chain.
theorem mk_min_one {N : ℕ} (hN : 1 ≤ N) :
    (⟨min 1 N, Nat.lt_succ_of_le (min_le_right 1 N)⟩ : Fin (N + 1)) = ⟨1, by omega⟩ := by
  ext; simp; omega

theorem mk_min_pred (N : ℕ) :
    (⟨min (N - 1) N, Nat.lt_succ_of_le (min_le_right (N - 1) N)⟩ : Fin (N + 1)) =
      ⟨N - 1, by omega⟩ := by
  ext; simp

-- **Symmetry of conditional fixation times of a single mutant.** For `N ≥ 2` individuals and
-- relative fitness `r > 0` of type A, the mean fixation time of a single A mutant conditioned on
-- its fixation equals that of a single B mutant conditioned on its fixation: `t^N_1 = t^0_{N-1}`.
theorem meanFixationTimeA_one_eq_meanFixationTimeB {r : ℝ} (hr : 0 < r) {N : ℕ} (hN : 2 ≤ N) :
    meanFixationTimeA N hr 1 = meanFixationTimeB N hr (N - 1) := by
  unfold meanFixationTimeA meanFixationTimeB
  rw [mk_min_one (by omega), mk_min_pred]
  exact condMeanAbsorptionTime_one_last_eq hN (isAbsorbingBirthDeath hr (by omega))

-- `t_fix` is the same for the fitnesses `r` and `1 / r`.
theorem meanFixationTimeA_one_inv {r : ℝ} (hr : 0 < r) {N : ℕ} (hN : 2 ≤ N) :
    meanFixationTimeA N hr 1 = meanFixationTimeA N (inv_pos.2 hr) 1 := by
  rw [meanFixationTimeA_eq_meanFixationTimeB_rev hr (by omega : 1 ≤ N),
    meanFixationTimeA_one_eq_meanFixationTimeB (inv_pos.2 hr) hN]

-- `1 / (a_j ρ_j) = N r ^ j (1 / (N - j) + 1 / (r j))` for the Moran chain, `0 < j < N`.
theorem one_div_moranUp_mul_rho {r : ℝ} (hr : 0 < r) {N j : ℕ} (hj0 : 0 < j) (hjN : j < N) :
    1 / (moranUp r N j * rho (moranUp r N) (moranDown r N) j) =
      N * r ^ j * (1 / ((N : ℝ) - j) + 1 / (r * j)) := by
  have h1 : (0 : ℝ) < j := by exact_mod_cast hj0
  have h2 : (j : ℝ) < N := by exact_mod_cast hjN
  have h3 : (N : ℝ) - j ≠ 0 := by linarith
  have h4 : (N : ℝ) ≠ 0 := by linarith
  have h5 : r * j + (N - j) ≠ 0 := by nlinarith
  rw [rho_eq hr hjN, moranUp]
  field_simp
  rw [← mul_pow, one_div_mul_cancel hr.ne', one_pow]

-- The summand of `t_fix` (`a = q ^ j`, `b = q ^ (N - j)`, `n = N`).
private theorem tfix_term (q a b n w : ℝ) (hq : 1 - q ≠ 0) (ha : a ≠ 0) (hab : 1 - a * b ≠ 0)
    (hn : n ≠ 0) (hw : w ≠ 0) :
    (1 - a) / (1 - q) * ((1 - a * b) / (1 - q) - (1 - a) / (1 - q)) /
        ((1 - a * b) / (1 - q) * (1 / (n * a⁻¹ * w))) =
      n / ((1 - q) * (1 - a * b)) * ((1 - a) * (1 - b) * w) := by
  field_simp
  ring

-- The summand of `t_1` (`a = q ^ j`, `b = q ^ (N - j)`, `n = N`).
private theorem t1_term (q a b n w : ℝ) (hq : 1 - q ≠ 0) (ha : a ≠ 0) (hab : 1 - a * b ≠ 0)
    (hn : n ≠ 0) (hw : w ≠ 0) :
    ((1 - a * b) / (1 - q) - (1 - a) / (1 - q)) /
        ((1 - a * b) / (1 - q) * (1 / (n * a⁻¹ * w))) =
      n / (1 - a * b) * ((1 - b) * w) := by
  field_simp
  ring

-- **Exact formula for `t_fix`.** For `N ≥ 2` individuals and relative fitness `r > 0`, `r ≠ 1`, of
-- type A, with `q = 1 / r`,
-- `t^N_1 = N / ((1 - q) (1 - q ^ N)) ∑_{j=1}^{N-1} (1 - q ^ j) (1 - q ^ (N - j)) w_j` with
-- `w_j = 1 / (N - j) + q / j`.
theorem meanFixationTimeA_one_eq {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) {N : ℕ} (hN : 2 ≤ N) :
    meanFixationTimeA N hr 1 = N / ((1 - r⁻¹) * (1 - r⁻¹ ^ N)) *
      ∑ j ∈ Ico 1 N, (1 - r⁻¹ ^ j) * (1 - r⁻¹ ^ (N - j)) * (1 / ((N : ℝ) - j) + r⁻¹ / j) := by
  unfold meanFixationTimeA
  rw [mk_min_one (by omega),
    condMeanAbsorptionTime_one_last_eq_sum hN (isAbsorbingBirthDeath hr (by omega)), mul_sum]
  have hq1 : 1 - r⁻¹ ≠ 0 := by
    rw [sub_ne_zero, Ne, eq_comm, inv_eq_one]; exact hr1
  have hqN : 1 - r⁻¹ ^ N ≠ 0 := by
    rw [sub_ne_zero, Ne, eq_comm, pow_eq_one_iff_of_nonneg (inv_nonneg.2 hr.le) (by omega),
      inv_eq_one]
    exact hr1
  refine sum_congr rfl fun j hj => ?_
  have hj0 : 0 < j := by simp at hj; omega
  have hjN : j < N := by simp at hj; omega
  have hw := one_div_moranUp_mul_rho hr hj0 hjN
  have hS := scale_eq hr hr1 hjN.le
  have hSN := scale_eq hr hr1 (le_refl N)
  set c := moranUp r N j * rho (moranUp r N) (moranDown r N) j
  have hc : c = 1 / (N * r ^ j * (1 / ((N : ℝ) - j) + 1 / (r * j))) := by
    rw [← hw, one_div_one_div]
  rw [hc, hS, hSN, ← pow_mul_pow_sub r⁻¹ hjN.le]
  have h1 : (0 : ℝ) < j := by exact_mod_cast hj0
  have h2 : (j : ℝ) < N := by exact_mod_cast hjN
  have h3 : (N : ℝ) - j ≠ 0 := by linarith
  have h4 : (N : ℝ) ≠ 0 := by linarith
  have hqj : r⁻¹ ^ j ≠ 0 := pow_ne_zero _ (inv_ne_zero hr.ne')
  have hqN' : 1 - r⁻¹ ^ j * r⁻¹ ^ (N - j) ≠ 0 := by rwa [pow_mul_pow_sub r⁻¹ hjN.le]
  have hw0 : 1 / ((N : ℝ) - j) + 1 / (r * j) ≠ 0 := by
    have : 0 < (N : ℝ) - j := by linarith
    positivity
  have hrj : r ^ j = (r⁻¹ ^ j)⁻¹ := by rw [inv_pow, inv_inv]
  have hrw : 1 / (r * (j : ℝ)) = r⁻¹ / j := by rw [one_div, mul_inv, div_eq_mul_inv]
  rw [hrj, hrw]
  rw [hrw] at hw0
  exact tfix_term _ _ _ _ _ hq1 hqj hqN' h4 hw0

-- **Exact formula for `t_1`.** For `N ≥ 2` individuals and relative fitness `r > 0`, `r ≠ 1`, of
-- type A, with `q = 1 / r`,
-- `t_1 = N / (1 - q ^ N) ∑_{j=1}^{N-1} (1 - q ^ (N - j)) (1 / (N - j) + q / j)`.
theorem meanAbsorptionTime_one_eq {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) {N : ℕ} (hN : 2 ≤ N) :
    meanAbsorptionTime N hr 1 = N / (1 - r⁻¹ ^ N) *
      ∑ j ∈ Ico 1 N, (1 - r⁻¹ ^ (N - j)) * (1 / ((N : ℝ) - j) + r⁻¹ / j) := by
  unfold meanAbsorptionTime
  rw [mk_min_one (by omega),
    meanAbsorptionTime_one_eq_sum hN (isAbsorbingBirthDeath hr (by omega)), mul_sum]
  have hq1 : 1 - r⁻¹ ≠ 0 := by
    rw [sub_ne_zero, Ne, eq_comm, inv_eq_one]; exact hr1
  have hqN : 1 - r⁻¹ ^ N ≠ 0 := by
    rw [sub_ne_zero, Ne, eq_comm, pow_eq_one_iff_of_nonneg (inv_nonneg.2 hr.le) (by omega),
      inv_eq_one]
    exact hr1
  refine sum_congr rfl fun j hj => ?_
  have hj0 : 0 < j := by simp at hj; omega
  have hjN : j < N := by simp at hj; omega
  have hw := one_div_moranUp_mul_rho hr hj0 hjN
  have hS := scale_eq hr hr1 hjN.le
  have hSN := scale_eq hr hr1 (le_refl N)
  set c := moranUp r N j * rho (moranUp r N) (moranDown r N) j
  have hc : c = 1 / (N * r ^ j * (1 / ((N : ℝ) - j) + 1 / (r * j))) := by
    rw [← hw, one_div_one_div]
  rw [hc, hS, hSN, ← pow_mul_pow_sub r⁻¹ hjN.le]
  have h1 : (0 : ℝ) < j := by exact_mod_cast hj0
  have h2 : (j : ℝ) < N := by exact_mod_cast hjN
  have h3 : (N : ℝ) - j ≠ 0 := by linarith
  have h4 : (N : ℝ) ≠ 0 := by linarith
  have hqj : r⁻¹ ^ j ≠ 0 := pow_ne_zero _ (inv_ne_zero hr.ne')
  have hqN' : 1 - r⁻¹ ^ j * r⁻¹ ^ (N - j) ≠ 0 := by rwa [pow_mul_pow_sub r⁻¹ hjN.le]
  have hw0 : 1 / ((N : ℝ) - j) + 1 / (r * j) ≠ 0 := by
    have : 0 < (N : ℝ) - j := by linarith
    positivity
  have hrj : r ^ j = (r⁻¹ ^ j)⁻¹ := by rw [inv_pow, inv_inv]
  have hrw : 1 / (r * (j : ℝ)) = r⁻¹ / j := by rw [one_div, mul_inv, div_eq_mul_inv]
  rw [hrj, hrw]
  rw [hrw] at hw0
  exact t1_term _ _ _ _ _ hq1 hqj hqN' h4 hw0

-- The summand of `t_1` in terms of `r` (`a = r ^ j`, `b = r ^ (N - j)`, `n = N`).
private theorem t1_term' (a b n w : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hab : 1 - a * b ≠ 0) :
    n / (1 - (a * b)⁻¹) * ((1 - b⁻¹) * w) = n / (1 - a * b) * ((a - a * b) * w) := by
  have h1 : 1 - (a * b)⁻¹ = -(1 - a * b) / (a * b) := by field_simp; ring
  have h2 : 1 - b⁻¹ = (b - 1) / b := by field_simp
  rw [h1, h2]
  have hab2 : -(1 - a * b) ≠ 0 := neg_ne_zero.2 hab
  field_simp
  ring

-- **Exact formula for `t_1` in terms of `r`.** For `N ≥ 2` individuals and relative fitness
-- `r > 0`, `r ≠ 1`, of type A,
-- `t_1 = N / (1 - r ^ N) ∑_{j=1}^{N-1} (r ^ j - r ^ N) (1 / (N - j) + 1 / (r j))`.
theorem meanAbsorptionTime_one_eq' {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) {N : ℕ} (hN : 2 ≤ N) :
    meanAbsorptionTime N hr 1 = N / (1 - r ^ N) *
      ∑ j ∈ Ico 1 N, (r ^ j - r ^ N) * (1 / ((N : ℝ) - j) + 1 / (r * j)) := by
  rw [meanAbsorptionTime_one_eq hr hr1 hN, mul_sum, mul_sum]
  have hrN : 1 - r ^ N ≠ 0 := by
    rw [sub_ne_zero, Ne, eq_comm, pow_eq_one_iff_of_nonneg hr.le (by omega)]
    exact hr1
  refine sum_congr rfl fun j hj => ?_
  have hjN : j < N := by simp at hj; omega
  have hrw : r⁻¹ / (j : ℝ) = 1 / (r * j) := by rw [one_div, mul_inv, div_eq_mul_inv]
  rw [hrw]
  have hsplit := (pow_mul_pow_sub r hjN.le).symm
  have hqN : 1 - r⁻¹ ^ N ≠ 0 := by
    rw [sub_ne_zero, Ne, eq_comm, pow_eq_one_iff_of_nonneg (inv_nonneg.2 hr.le) (by omega),
      inv_eq_one]
    exact hr1
  simp only [inv_pow] at hqN ⊢
  rw [hsplit] at hrN hqN ⊢
  have ha : r ^ j ≠ 0 := pow_ne_zero _ hr.ne'
  have hb : r ^ (N - j) ≠ 0 := pow_ne_zero _ hr.ne'
  exact t1_term' _ _ _ _ ha hb hrN

/-! ### Asymptotics for a single mutant -/

-- The sum in `t_fix`: `(1 + q) ((1 + q ^ N) H_{N-1} - B - C)`, with
-- `B = ∑_{j=1}^{N-1} q ^ j / (N - j)` and `C = ∑_{j=1}^{N-1} q ^ j / j`.
theorem tfix_sum_eq (q : ℝ) (N : ℕ) :
    ∑ j ∈ Ico 1 N, (1 - q ^ j) * (1 - q ^ (N - j)) * (1 / ((N : ℝ) - j) + q / j) =
      (1 + q) * ((1 + q ^ N) * harmonic (N - 1) - ∑ j ∈ Ico 1 N, q ^ j / ((N : ℝ) - j) -
        ∑ j ∈ Ico 1 N, q ^ j / j) := by
  have key : ∀ j ∈ Ico 1 N, (1 - q ^ j) * (1 - q ^ (N - j)) * (1 / ((N : ℝ) - j) + q / j) =
      (1 + q ^ N) * (1 / ((N : ℝ) - j)) + (1 + q ^ N) * q * (1 / (j : ℝ)) -
        q ^ j / ((N : ℝ) - j) - q * (q ^ j / j) - q ^ (N - j) / ((N : ℝ) - j) -
          q * (q ^ (N - j) / j) := by
    intro j hj
    have hjN : j ≤ N := by simp at hj; omega
    rw [← pow_mul_pow_sub q hjN]
    ring
  rw [sum_congr rfl key]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [sum_Ico_one_div_sub_eq_harmonic, sum_Ico_one_div_eq_harmonic, sum_Ico_pow_reflect_div_sub,
    sum_Ico_pow_reflect_div]
  ring

-- The sum in `t_1` for `r > 1`: `(1 + q) H_{N-1} - C - q B` (`B`, `C` as above).
theorem t1_sum_eq (q : ℝ) (N : ℕ) :
    ∑ j ∈ Ico 1 N, (1 - q ^ (N - j)) * (1 / ((N : ℝ) - j) + q / j) =
      (1 + q) * harmonic (N - 1) - ∑ j ∈ Ico 1 N, q ^ j / j -
        q * ∑ j ∈ Ico 1 N, q ^ j / ((N : ℝ) - j) := by
  have key : ∀ j ∈ Ico 1 N, (1 - q ^ (N - j)) * (1 / ((N : ℝ) - j) + q / j) =
      1 / ((N : ℝ) - j) + q * (1 / (j : ℝ)) - q ^ (N - j) / ((N : ℝ) - j) -
        q * (q ^ (N - j) / j) := by
    intro j _
    ring
  rw [sum_congr rfl key]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [sum_Ico_one_div_sub_eq_harmonic, sum_Ico_one_div_eq_harmonic, sum_Ico_pow_reflect_div_sub,
    sum_Ico_pow_reflect_div]
  ring

-- The sum in `t_1` for `r < 1`: `B + C / r - r ^ N (1 + 1 / r) H_{N-1}`, with `B`, `C` as above for
-- `q = r`.
theorem t1_sum_eq' (p : ℝ) (N : ℕ) :
    ∑ j ∈ Ico 1 N, (p ^ j - p ^ N) * (1 / ((N : ℝ) - j) + 1 / (p * j)) =
      ∑ j ∈ Ico 1 N, p ^ j / ((N : ℝ) - j) + p⁻¹ * ∑ j ∈ Ico 1 N, p ^ j / j -
        p ^ N * (1 + p⁻¹) * harmonic (N - 1) := by
  have key : ∀ j ∈ Ico 1 N, (p ^ j - p ^ N) * (1 / ((N : ℝ) - j) + 1 / (p * j)) =
      p ^ j / ((N : ℝ) - j) + p⁻¹ * (p ^ j / j) - p ^ N * (1 / ((N : ℝ) - j)) -
        p ^ N * p⁻¹ * (1 / (j : ℝ)) := by
    intro j _
    rw [one_div (p * _), mul_inv]
    ring
  rw [sum_congr rfl key]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [sum_Ico_one_div_sub_eq_harmonic, sum_Ico_one_div_eq_harmonic]
  ring

-- Asymptotics of `t_fix` for `r > 1`, in terms of `q = 1 / r ∈ (0, 1)`.
theorem isBigO_tfix {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (fun N : ℕ => (N : ℝ) / ((1 - q) * (1 - q ^ N)) *
        ∑ j ∈ Ico 1 N, (1 - q ^ j) * (1 - q ^ (N - j)) * (1 / ((N : ℝ) - j) + q / j) -
      ((N : ℝ) * ((1 + q) / (1 - q)) * (log N + eulerMascheroniConstant + log (1 - q)) -
        (1 + q) ^ 2 / (2 * (1 - q) ^ 2))) =O[atTop] (fun N : ℕ => (N : ℝ)⁻¹) := by
  set c := (1 + q) / (1 - q)
  have hq1' : 0 < 1 - q := by linarith
  have hE1 := Real.isBigO_harmonic_pred_sub_log
  have hE2 := Real.isBigO_sum_Ico_pow_div_sub_sub hq0.le hq1
  have hE3 := Real.isBigO_sum_Ico_pow_div_add_log hq0.le hq1
  have hH := isBigO_pow_mul_harmonic hq0.le hq1
  have hT := isBigO_mul_mul_pow_div_one_sub_pow (c := 4) hq0.le hq1
    (X := fun N => (1 + q ^ N) * harmonic (N - 1) - ∑ j ∈ Ico 1 N, q ^ j / ((N : ℝ) - j) -
      ∑ j ∈ Ico 1 N, q ^ j / j) (by
    filter_upwards with N
    have hH := harmonic_pred_le N
    have hH0 := harmonic_pred_nonneg N
    have hB := sum_Ico_pow_div_sub_le hq0.le hq1.le N
    have hB0 := sum_Ico_pow_div_sub_nonneg hq0.le N
    have hC := sum_Ico_pow_div_le hq0.le hq1.le N
    have hC0 := sum_Ico_pow_div_nonneg hq0.le N
    have hqN : q ^ N ≤ 1 := pow_le_one₀ hq0.le hq1.le
    have hqN0 : 0 ≤ q ^ N := pow_nonneg hq0.le N
    rw [abs_le]
    constructor <;> nlinarith)
  refine ((((hE1.const_mul_left c).add (hH.const_mul_left c)).sub (hE2.const_mul_left c)).sub
    (hE3.const_mul_left c)).add (hT.const_mul_left c) |>.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hqN : 1 - q ^ N ≠ 0 := by
    have : q ^ N < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
    linarith
  rw [tfix_sum_eq]
  simp only [c]
  field_simp
  ring

-- Asymptotics of `t_1` for `r > 1`, in terms of `q = 1 / r ∈ (0, 1)`.
theorem isBigO_t1_of_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (fun N : ℕ => (N : ℝ) / (1 - q ^ N) *
        ∑ j ∈ Ico 1 N, (1 - q ^ (N - j)) * (1 / ((N : ℝ) - j) + q / j) -
      ((1 + q) * N * log N + ((1 + q) * eulerMascheroniConstant + log (1 - q)) * N -
        (1 + q ^ 2) / (2 * (1 - q)))) =O[atTop] (fun N : ℕ => (N : ℝ)⁻¹) := by
  have hq1' : 0 < 1 - q := by linarith
  have hE1 := Real.isBigO_harmonic_pred_sub_log
  have hE2 := Real.isBigO_sum_Ico_pow_div_sub_sub hq0.le hq1
  have hE3 := Real.isBigO_sum_Ico_pow_div_add_log hq0.le hq1
  have hT := isBigO_mul_mul_pow_div_one_sub_pow (c := 4) hq0.le hq1
    (X := fun N => (1 + q) * harmonic (N - 1) - ∑ j ∈ Ico 1 N, q ^ j / j -
      q * ∑ j ∈ Ico 1 N, q ^ j / ((N : ℝ) - j)) (by
    filter_upwards with N
    have hH := harmonic_pred_le N
    have hH0 := harmonic_pred_nonneg N
    have hB := sum_Ico_pow_div_sub_le hq0.le hq1.le N
    have hB0 := sum_Ico_pow_div_sub_nonneg hq0.le N
    have hC := sum_Ico_pow_div_le hq0.le hq1.le N
    have hC0 := sum_Ico_pow_div_nonneg hq0.le N
    rw [abs_le]
    constructor <;> nlinarith)
  refine (((hE1.const_mul_left (1 + q)).sub hE3).sub (hE2.const_mul_left q)).add hT
    |>.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hqN : 1 - q ^ N ≠ 0 := by
    have : q ^ N < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
    linarith
  rw [t1_sum_eq]
  field_simp
  ring

-- Asymptotics of `t_1` for `0 < r < 1`.
theorem isBigO_t1_of_lt_one' {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (fun N : ℕ => (N : ℝ) / (1 - p ^ N) *
        ∑ j ∈ Ico 1 N, (p ^ j - p ^ N) * (1 / ((N : ℝ) - j) + 1 / (p * j)) -
      (-log (1 - p) / p * N + p / (1 - p))) =O[atTop] (fun N : ℕ => (N : ℝ)⁻¹) := by
  have hp1' : 0 < 1 - p := by linarith
  have hE2 := Real.isBigO_sum_Ico_pow_div_sub_sub hp0.le hp1
  have hE3 := Real.isBigO_sum_Ico_pow_div_add_log hp0.le hp1
  have hH := isBigO_pow_mul_harmonic hp0.le hp1
  have hT := isBigO_mul_mul_pow_div_one_sub_pow (c := 1 + p⁻¹ + 2 * (1 + p⁻¹)) hp0.le hp1
    (X := fun N => ∑ j ∈ Ico 1 N, p ^ j / ((N : ℝ) - j) + p⁻¹ * ∑ j ∈ Ico 1 N, p ^ j / j -
      p ^ N * (1 + p⁻¹) * harmonic (N - 1)) (by
    filter_upwards with N
    have hH := harmonic_pred_le N
    have hH0 := harmonic_pred_nonneg N
    have hB := sum_Ico_pow_div_sub_le hp0.le hp1.le N
    have hB0 := sum_Ico_pow_div_sub_nonneg hp0.le N
    have hC := sum_Ico_pow_div_le hp0.le hp1.le N
    have hC0 := sum_Ico_pow_div_nonneg hp0.le N
    have hpN : p ^ N ≤ 1 := pow_le_one₀ hp0.le hp1.le
    have hpN0 : 0 ≤ p ^ N := pow_nonneg hp0.le N
    have hpi : 0 < p⁻¹ := inv_pos.2 hp0
    have h1 : p⁻¹ * ∑ j ∈ Ico 1 N, p ^ j / (j : ℝ) ≤ p⁻¹ * N := by gcongr
    have h2 : 0 ≤ p⁻¹ * ∑ j ∈ Ico 1 N, p ^ j / (j : ℝ) := by positivity
    have h3 : p ^ N * (1 + p⁻¹) * harmonic (N - 1) ≤ 1 * (1 + p⁻¹) * N := by
      gcongr
    have h4 : 0 ≤ p ^ N * (1 + p⁻¹) * harmonic (N - 1) := by positivity
    rw [abs_le]
    constructor <;> nlinarith)
  refine ((hE2.add (hE3.const_mul_left p⁻¹)).sub (hH.const_mul_left (1 + p⁻¹))).add hT
    |>.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hpN : 1 - p ^ N ≠ 0 := by
    have : p ^ N < 1 := pow_lt_one₀ hp0.le hp1 (by omega)
    linarith
  rw [t1_sum_eq']
  field_simp
  ring

/-! ### The neutral process -/

-- In the neutral process, `a_j ρ_j = j (N - j) / N²`.
theorem moranUp_mul_rho_one {N j : ℕ} (hjN : j < N) :
    moranUp 1 N j * rho (moranUp 1 N) (moranDown 1 N) j = j * ((N : ℝ) - j) / (N : ℝ) ^ 2 := by
  rw [rho_eq one_pos hjN, inv_one, one_pow, mul_one, moranUp]
  have h : (1 : ℝ) * j + (N - j) = N := by ring
  rw [h, one_mul]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN' : (N : ℝ) ≠ 0 := by positivity
  field_simp

-- The neutral conditional fixation time: `t^N_i = N² (N - i) / i ∑_{j=1}^{i} 1 / (N - j) - N`.
theorem meanFixationTimeA_neutral {N i : ℕ} (hi0 : 0 < i) (hiN : i < N) :
    meanFixationTimeA N one_pos i =
      (N : ℝ) ^ 2 * (N - i) / i * ∑ j ∈ Ico 1 (i + 1), 1 / ((N : ℝ) - j) - N := by
  unfold meanFixationTimeA
  have hmk : (⟨min i N, Nat.lt_succ_of_le (min_le_right i N)⟩ : Fin (N + 1)) =
      ⟨i, by omega⟩ := by ext; simp; omega
  rw [hmk, condMeanAbsorptionTime_last_eq (by omega) (isAbsorbingBirthDeath one_pos (by omega))
    (by simp [Fin.ext_iff]; omega)]
  simp only
  unfold potential
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hi0' : (0 : ℝ) < i := by exact_mod_cast hi0
  have hiN' : (i : ℝ) < N := by exact_mod_cast hiN
  have h1 : ∑ j ∈ Ico 1 (i + 1), scale (moranUp 1 N) (moranDown 1 N) j *
      ((scale (moranUp 1 N) (moranDown 1 N) j / scale (moranUp 1 N) (moranDown 1 N) N) /
        (moranUp 1 N j * rho (moranUp 1 N) (moranDown 1 N) j)) =
      ∑ j ∈ Ico 1 (i + 1), ((N : ℝ) ^ 2 * (1 / ((N : ℝ) - j)) - N) := by
    refine sum_congr rfl fun j hj => ?_
    have hj0 : 0 < j := by simp at hj; omega
    have hjN : j < N := by simp at hj; omega
    have hj0' : (0 : ℝ) < j := by exact_mod_cast hj0
    have hjN' : (j : ℝ) < N := by exact_mod_cast hjN
    have hNj : (N : ℝ) - j ≠ 0 := by linarith
    rw [scale_eq_of_one hjN.le, scale_eq_of_one le_rfl, moranUp_mul_rho_one hjN]
    field_simp
    ring
  have h2 : ∑ j ∈ Ico (i + 1) N, (scale (moranUp 1 N) (moranDown 1 N) N -
      scale (moranUp 1 N) (moranDown 1 N) j) *
      ((scale (moranUp 1 N) (moranDown 1 N) j / scale (moranUp 1 N) (moranDown 1 N) N) /
        (moranUp 1 N j * rho (moranUp 1 N) (moranDown 1 N) j)) =
      ∑ _j ∈ Ico (i + 1) N, (N : ℝ) := by
    refine sum_congr rfl fun j hj => ?_
    have hj0 : 0 < j := by simp at hj; omega
    have hjN : j < N := by simp at hj; omega
    have hj0' : (0 : ℝ) < j := by exact_mod_cast hj0
    have hjN' : (j : ℝ) < N := by exact_mod_cast hjN
    have hNj : (N : ℝ) - j ≠ 0 := by linarith
    rw [scale_eq_of_one hjN.le, scale_eq_of_one le_rfl, moranUp_mul_rho_one hjN]
    field_simp
  rw [h1, h2, sum_sub_distrib, ← mul_sum, sum_const, sum_const, Nat.card_Ico, Nat.card_Ico,
    scale_eq_of_one hiN.le, scale_eq_of_one le_rfl]
  simp only [nsmul_eq_mul]
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  field_simp
  ring

-- Asymptotics of the neutral conditional fixation time for a fixed initial fraction.
theorem isBigO_neutral {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    (fun m : ℕ => meanFixationTimeA (m * b) one_pos (m * a) -
      (-((1 - (a : ℝ) / b) * log (1 - (a : ℝ) / b) / ((a : ℝ) / b)) * ((m * b : ℕ) : ℝ) ^ 2 -
        ((m * b : ℕ) : ℝ) / 2)) =O[atTop] (fun _ : ℕ => (1 : ℝ)) := by
  refine IsBigO.of_bound ((b - a : ℝ) / a + (b : ℝ) ^ 2 / (a * (b - a))) ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  have hb' : (0 : ℝ) < b := by linarith
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set N := m * b with hNdef
  set i := m * a with hidef
  have hi0 : 0 < i := Nat.mul_pos (by omega) ha
  have hiN : i < N := Nat.mul_lt_mul_of_pos_left hab (by omega)
  have hNR : (N : ℝ) = m * b := by rw [hNdef]; push_cast; ring
  have hiR : (i : ℝ) = m * a := by rw [hidef]; push_cast; ring
  have hN1 : 1 ≤ N := by omega
  have hM1 : 1 ≤ N - i := by omega
  have hMR : ((N - i : ℕ) : ℝ) = m * (b - a) := by
    rw [Nat.cast_sub hiN.le, hNR, hiR]; ring
  -- harmonic expansions at `N` and `N - i`
  have eN := Real.abs_harmonic_sub_log_sub_eulerMascheroniConstant_sub_le hN1
  have eM := Real.abs_harmonic_sub_log_sub_eulerMascheroniConstant_sub_le hM1
  have hpN : (harmonic (N - 1) : ℝ) = harmonic N - 1 / N := by
    obtain ⟨k, hk⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    rw [hk]; simp [harmonic_succ]
  have hpM : (harmonic (N - 1 - i) : ℝ) = harmonic (N - i) - 1 / ((N - i : ℕ) : ℝ) := by
    obtain ⟨k, hk⟩ : ∃ k, N - i = k + 1 := ⟨N - i - 1, by omega⟩
    rw [show N - 1 - i = k by omega, hk]; simp [harmonic_succ]
  rw [meanFixationTimeA_neutral hi0 hiN, sum_Ico_succ_one_div_sub_eq hiN, hpN, hpM]
  set EN := (harmonic N : ℝ) - log N - eulerMascheroniConstant - 1 / (2 * N) with hEN
  set EM := (harmonic (N - i) : ℝ) - log ((N - i : ℕ) : ℝ) - eulerMascheroniConstant -
    1 / (2 * ((N - i : ℕ) : ℝ)) with hEM
  have hlog : log (N : ℝ) - log ((N - i : ℕ) : ℝ) = -log (1 - (a : ℝ) / b) := by
    rw [← log_div (by positivity) (by rw [hMR]; positivity), hNR, hMR, ← log_inv]
    congr 1
    field_simp
  have hkey : (N : ℝ) ^ 2 * (N - i) / i * ((harmonic N : ℝ) - 1 / N -
      ((harmonic (N - i) : ℝ) - 1 / ((N - i : ℕ) : ℝ))) - N -
      (-((1 - (a : ℝ) / b) * log (1 - (a : ℝ) / b) / ((a : ℝ) / b)) * (N : ℝ) ^ 2 - (N : ℝ) / 2) =
      (N : ℝ) ^ 2 * (N - i) / i * (EN - EM) := by
    have hH : (harmonic N : ℝ) - 1 / N - ((harmonic (N - i) : ℝ) - 1 / ((N - i : ℕ) : ℝ)) =
        EN - EM + (log (N : ℝ) - log ((N - i : ℕ) : ℝ)) - 1 / (2 * N) +
          1 / (2 * ((N - i : ℕ) : ℝ)) := by
      rw [hEN, hEM]
      field_simp
      ring
    rw [hH, hlog, hMR, hNR, hiR]
    field_simp
    ring
  have hcast : ((m * b : ℕ) : ℝ) = N := by rw [hNdef]
  rw [hcast, hkey, Real.norm_eq_abs, norm_one, mul_one, abs_mul]
  have hfac : |(N : ℝ) ^ 2 * (N - i) / i| = (N : ℝ) ^ 2 * (N - i) / i := by
    apply abs_of_nonneg
    have : (i : ℝ) ≤ N := by exact_mod_cast hiN.le
    have : (0 : ℝ) ≤ i := i.cast_nonneg
    positivity
  rw [hfac]
  have hEMb : |EM| ≤ 1 / ((N - i : ℕ) : ℝ) ^ 2 := eM
  have hENb : |EN| ≤ 1 / (N : ℝ) ^ 2 := eN
  calc (N : ℝ) ^ 2 * (N - i) / i * |EN - EM|
      ≤ (N : ℝ) ^ 2 * (N - i) / i * (1 / (N : ℝ) ^ 2 + 1 / ((N - i : ℕ) : ℝ) ^ 2) := by
        gcongr
        · exact hfac ▸ abs_nonneg _
        · exact (abs_sub _ _).trans (add_le_add hENb hEMb)
    _ = (b - a : ℝ) / a + (b : ℝ) ^ 2 / (a * (b - a)) := by
        rw [hMR, hNR, hiR]
        have hba : (b : ℝ) - a ≠ 0 := by linarith
        field_simp

/-! ### Exact formulas for a general initial state -/

-- The weight `1 / (a_j ρ_j) = N q⁻ʲ (1 / (N - j) + q / j)` with `q = r⁻¹`, `0 < j < N`.
theorem one_div_moranUp_mul_rho' {r : ℝ} (hr : 0 < r) {N j : ℕ} (hj0 : 0 < j) (hjN : j < N) :
    1 / (moranUp r N j * rho (moranUp r N) (moranDown r N) j) =
      N * (r⁻¹ ^ j)⁻¹ * (1 / ((N : ℝ) - j) + r⁻¹ / j) := by
  rw [one_div_moranUp_mul_rho hr hj0 hjN, inv_pow, inv_inv, one_div (r * _), mul_inv,
    div_eq_mul_inv r⁻¹]

-- Exact formula for `t_i`, `0 < i < N`, `r ≠ 1`, `q = r⁻¹`.
theorem meanAbsorptionTime_eq {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) {N i : ℕ} (hi0 : 0 < i)
    (hiN : i < N) :
    meanAbsorptionTime N hr i = N / ((1 - r⁻¹) * (1 - r⁻¹ ^ N)) *
      ((1 - r⁻¹ ^ (N - i)) * ∑ j ∈ Ico 1 (i + 1), (1 - r⁻¹ ^ j) * r⁻¹ ^ (i - j) *
          (1 / ((N : ℝ) - j) + r⁻¹ / j) +
        (1 - r⁻¹ ^ i) * ∑ j ∈ Ico (i + 1) N, (1 - r⁻¹ ^ (N - j)) *
          (1 / ((N : ℝ) - j) + r⁻¹ / j)) := by
  set q := r⁻¹ with hq
  have hq0 : 0 < q := inv_pos.2 hr
  have hq1 : 1 - q ≠ 0 := by rw [hq, sub_ne_zero, Ne, eq_comm, inv_eq_one]; exact hr1
  have hqN : 1 - q ^ N ≠ 0 := by
    rw [hq, sub_ne_zero, Ne, eq_comm, pow_eq_one_iff_of_nonneg (inv_nonneg.2 hr.le) (by omega),
      inv_eq_one]
    exact hr1
  unfold meanAbsorptionTime
  have hmk : (⟨min i N, Nat.lt_succ_of_le (min_le_right i N)⟩ : Fin (N + 1)) =
      ⟨i, by omega⟩ := by ext; simp; omega
  rw [hmk, meanAbsorptionTime_eq_potential (by omega) (isAbsorbingBirthDeath hr (by omega))]
  simp only
  unfold potential
  have h1 : ∑ j ∈ Ico 1 (i + 1), scale (moranUp r N) (moranDown r N) j *
      (1 / (moranUp r N j * rho (moranUp r N) (moranDown r N) j)) =
      N / ((1 - q) * q ^ i) * ∑ j ∈ Ico 1 (i + 1), (1 - q ^ j) * q ^ (i - j) *
        (1 / ((N : ℝ) - j) + q / j) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj0 : 0 < j := by simp at hj; omega
    have hji : j ≤ i := by simp at hj; omega
    rw [one_div_moranUp_mul_rho' hr hj0 (by omega), scale_eq hr hr1 (by omega), ← hq,
      ← pow_mul_pow_sub q hji]
    have hqj : q ^ j ≠ 0 := pow_ne_zero _ hq0.ne'
    have hqij : q ^ (i - j) ≠ 0 := pow_ne_zero _ hq0.ne'
    field_simp
  have h2 : ∑ j ∈ Ico (i + 1) N, (scale (moranUp r N) (moranDown r N) N -
      scale (moranUp r N) (moranDown r N) j) *
      (1 / (moranUp r N j * rho (moranUp r N) (moranDown r N) j)) =
      N / (1 - q) * ∑ j ∈ Ico (i + 1) N, (1 - q ^ (N - j)) * (1 / ((N : ℝ) - j) + q / j) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj0 : 0 < j := by simp at hj; omega
    have hjN : j < N := by simp at hj; omega
    rw [one_div_moranUp_mul_rho' hr hj0 hjN, scale_eq hr hr1 hjN.le, scale_eq hr hr1 le_rfl, ← hq,
      ← pow_mul_pow_sub q hjN.le]
    have hqj : q ^ j ≠ 0 := pow_ne_zero _ hq0.ne'
    field_simp
    ring
  rw [h1, h2, scale_eq hr hr1 hiN.le, scale_eq hr hr1 le_rfl, ← hq, ← pow_mul_pow_sub q hiN.le]
  rw [← pow_mul_pow_sub q hiN.le] at hqN
  have hqi : q ^ i ≠ 0 := pow_ne_zero _ hq0.ne'
  field_simp
  ring

-- Exact formula for `t^N_i`, `0 < i < N`, `r ≠ 1`, `q = r⁻¹`.
theorem meanFixationTimeA_eq {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) {N i : ℕ} (hi0 : 0 < i)
    (hiN : i < N) :
    meanFixationTimeA N hr i = N / ((1 - r⁻¹) * (1 - r⁻¹ ^ N)) *
      ((1 - r⁻¹ ^ (N - i)) / (1 - r⁻¹ ^ i) * ∑ j ∈ Ico 1 (i + 1), (1 - r⁻¹ ^ j) ^ 2 *
          r⁻¹ ^ (i - j) * (1 / ((N : ℝ) - j) + r⁻¹ / j) +
        ∑ j ∈ Ico (i + 1) N, (1 - r⁻¹ ^ (N - j)) * (1 - r⁻¹ ^ j) *
          (1 / ((N : ℝ) - j) + r⁻¹ / j)) := by
  set q := r⁻¹ with hq
  have hq0 : 0 < q := inv_pos.2 hr
  have hq1 : 1 - q ≠ 0 := by rw [hq, sub_ne_zero, Ne, eq_comm, inv_eq_one]; exact hr1
  have hqN : 1 - q ^ N ≠ 0 := by
    rw [hq, sub_ne_zero, Ne, eq_comm, pow_eq_one_iff_of_nonneg (inv_nonneg.2 hr.le) (by omega),
      inv_eq_one]
    exact hr1
  have hqi1 : 1 - q ^ i ≠ 0 := by
    rw [hq, sub_ne_zero, Ne, eq_comm, pow_eq_one_iff_of_nonneg (inv_nonneg.2 hr.le) (by omega),
      inv_eq_one]
    exact hr1
  unfold meanFixationTimeA
  have hmk : (⟨min i N, Nat.lt_succ_of_le (min_le_right i N)⟩ : Fin (N + 1)) =
      ⟨i, by omega⟩ := by ext; simp; omega
  rw [hmk, condMeanAbsorptionTime_last_eq (by omega) (isAbsorbingBirthDeath hr (by omega))
    (by simp [Fin.ext_iff]; omega)]
  simp only
  unfold potential
  have h1 : ∑ j ∈ Ico 1 (i + 1), scale (moranUp r N) (moranDown r N) j *
      ((scale (moranUp r N) (moranDown r N) j / scale (moranUp r N) (moranDown r N) N) /
        (moranUp r N j * rho (moranUp r N) (moranDown r N) j)) =
      N / ((1 - q) * (1 - q ^ N) * q ^ i) * ∑ j ∈ Ico 1 (i + 1), (1 - q ^ j) ^ 2 * q ^ (i - j) *
        (1 / ((N : ℝ) - j) + q / j) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj0 : 0 < j := by simp at hj; omega
    have hji : j ≤ i := by simp at hj; omega
    rw [div_eq_mul_one_div _ (moranUp r N j * _), one_div_moranUp_mul_rho' hr hj0 (by omega),
      scale_eq hr hr1 (by omega), scale_eq hr hr1 le_rfl, ← hq, ← pow_mul_pow_sub q hji]
    have hqj : q ^ j ≠ 0 := pow_ne_zero _ hq0.ne'
    have hqij : q ^ (i - j) ≠ 0 := pow_ne_zero _ hq0.ne'
    field_simp
  have h2 : ∑ j ∈ Ico (i + 1) N, (scale (moranUp r N) (moranDown r N) N -
      scale (moranUp r N) (moranDown r N) j) *
      ((scale (moranUp r N) (moranDown r N) j / scale (moranUp r N) (moranDown r N) N) /
        (moranUp r N j * rho (moranUp r N) (moranDown r N) j)) =
      N / ((1 - q) * (1 - q ^ N)) * ∑ j ∈ Ico (i + 1) N, (1 - q ^ (N - j)) * (1 - q ^ j) *
        (1 / ((N : ℝ) - j) + q / j) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj0 : 0 < j := by simp at hj; omega
    have hjN : j < N := by simp at hj; omega
    rw [div_eq_mul_one_div _ (moranUp r N j * _), one_div_moranUp_mul_rho' hr hj0 hjN,
      scale_eq hr hr1 hjN.le, scale_eq hr hr1 le_rfl, ← hq]
    rw [← pow_mul_pow_sub q hjN.le] at hqN ⊢
    have hqj : q ^ j ≠ 0 := pow_ne_zero _ hq0.ne'
    field_simp
    ring
  rw [h1, h2, scale_eq hr hr1 hiN.le, scale_eq hr hr1 le_rfl, ← hq, ← pow_mul_pow_sub q hiN.le]
  rw [← pow_mul_pow_sub q hiN.le] at hqN
  have hqi : q ^ i ≠ 0 := pow_ne_zero _ hq0.ne'
  field_simp
  ring

-- Exact formula for `t^0_i`, `0 < i < N`, `r ≠ 1`, `q = r⁻¹`.
theorem meanFixationTimeB_eq {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) {N i : ℕ} (hi0 : 0 < i)
    (hiN : i < N) :
    meanFixationTimeB N hr i = N / ((1 - r⁻¹) * (1 - r⁻¹ ^ N)) *
      (∑ j ∈ Ico 1 (i + 1), (1 - r⁻¹ ^ j) * (1 - r⁻¹ ^ (N - j)) *
          (1 / ((N : ℝ) - j) + r⁻¹ / j) +
        (1 - r⁻¹ ^ i) / (1 - r⁻¹ ^ (N - i)) * ∑ j ∈ Ico (i + 1) N, r⁻¹ ^ (j - i) *
          (1 - r⁻¹ ^ (N - j)) ^ 2 * (1 / ((N : ℝ) - j) + r⁻¹ / j)) := by
  set q := r⁻¹ with hq
  have hq0 : 0 < q := inv_pos.2 hr
  have hq1 : 1 - q ≠ 0 := by rw [hq, sub_ne_zero, Ne, eq_comm, inv_eq_one]; exact hr1
  have hqN : 1 - q ^ N ≠ 0 := by
    rw [hq, sub_ne_zero, Ne, eq_comm, pow_eq_one_iff_of_nonneg (inv_nonneg.2 hr.le) (by omega),
      inv_eq_one]
    exact hr1
  have hqNi : 1 - q ^ (N - i) ≠ 0 := by
    rw [hq, sub_ne_zero, Ne, eq_comm, pow_eq_one_iff_of_nonneg (inv_nonneg.2 hr.le) (by omega),
      inv_eq_one]
    exact hr1
  unfold meanFixationTimeB
  have hmk : (⟨min i N, Nat.lt_succ_of_le (min_le_right i N)⟩ : Fin (N + 1)) =
      ⟨i, by omega⟩ := by ext; simp; omega
  rw [hmk, condMeanAbsorptionTime_zero_eq (by omega) (isAbsorbingBirthDeath hr (by omega))
    (by simp [Fin.ext_iff]; omega)]
  simp only
  unfold potential
  have h1 : ∑ j ∈ Ico 1 (i + 1), scale (moranUp r N) (moranDown r N) j *
      ((1 - scale (moranUp r N) (moranDown r N) j / scale (moranUp r N) (moranDown r N) N) /
        (moranUp r N j * rho (moranUp r N) (moranDown r N) j)) =
      N / ((1 - q) * (1 - q ^ N)) * ∑ j ∈ Ico 1 (i + 1), (1 - q ^ j) * (1 - q ^ (N - j)) *
        (1 / ((N : ℝ) - j) + q / j) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj0 : 0 < j := by simp at hj; omega
    have hjN : j < N := by simp at hj; omega
    rw [div_eq_mul_one_div _ (moranUp r N j * _), one_div_moranUp_mul_rho' hr hj0 hjN,
      scale_eq hr hr1 hjN.le, scale_eq hr hr1 le_rfl, ← hq]
    rw [← pow_mul_pow_sub q hjN.le] at hqN ⊢
    have hqj : q ^ j ≠ 0 := pow_ne_zero _ hq0.ne'
    field_simp
    ring
  have h2 : ∑ j ∈ Ico (i + 1) N, (scale (moranUp r N) (moranDown r N) N -
      scale (moranUp r N) (moranDown r N) j) *
      ((1 - scale (moranUp r N) (moranDown r N) j / scale (moranUp r N) (moranDown r N) N) /
        (moranUp r N j * rho (moranUp r N) (moranDown r N) j)) =
      N * q ^ i / ((1 - q) * (1 - q ^ N)) * ∑ j ∈ Ico (i + 1) N, q ^ (j - i) *
        (1 - q ^ (N - j)) ^ 2 * (1 / ((N : ℝ) - j) + q / j) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj0 : 0 < j := by simp at hj; omega
    have hjN : j < N := by simp at hj; omega
    have hij : i ≤ j := by simp at hj; omega
    rw [div_eq_mul_one_div _ (moranUp r N j * _), one_div_moranUp_mul_rho' hr hj0 hjN,
      scale_eq hr hr1 hjN.le, scale_eq hr hr1 le_rfl, ← hq]
    have hsplit : q ^ j = q ^ i * q ^ (j - i) := (pow_mul_pow_sub q hij).symm
    rw [← pow_mul_pow_sub q hjN.le] at hqN ⊢
    rw [hsplit] at hqN ⊢
    have hqi : q ^ i ≠ 0 := pow_ne_zero _ hq0.ne'
    have hqji : q ^ (j - i) ≠ 0 := pow_ne_zero _ hq0.ne'
    field_simp
    ring
  rw [h1, h2, scale_eq hr hr1 hiN.le, scale_eq hr hr1 le_rfl, ← hq, ← pow_mul_pow_sub q hiN.le]
  rw [← pow_mul_pow_sub q hiN.le] at hqN
  have hqi : q ^ i ≠ 0 := pow_ne_zero _ hq0.ne'
  have hrest : 1 - (1 - q ^ i) / (1 - q) / ((1 - q ^ i * q ^ (N - i)) / (1 - q)) =
      q ^ i * (1 - q ^ (N - i)) / (1 - q ^ i * q ^ (N - i)) := by
    field_simp
    ring
  rw [hrest]
  generalize (∑ j ∈ Ico 1 (i + 1), (1 - q ^ j) * (1 - q ^ (N - j)) *
    (1 / ((N : ℝ) - j) + q / j)) = X
  generalize (∑ j ∈ Ico (i + 1) N, q ^ (j - i) * (1 - q ^ (N - j)) ^ 2 *
    (1 / ((N : ℝ) - j) + q / j)) = Y
  field_simp
  ring

/-! ### Asymptotics for a fixed initial fraction -/

-- The weights `w_j = 1 / (N - j) + q / j` lie in `[0, 2]` for `0 < j < N`, `0 ≤ q ≤ 1`.
theorem w_nonneg {q : ℝ} (hq0 : 0 ≤ q) {N j : ℕ} (hjN : j < N) :
    0 ≤ 1 / ((N : ℝ) - j) + q / j := by
  have : (j : ℝ) < N := by exact_mod_cast hjN
  have : 0 < (N : ℝ) - j := by linarith
  exact add_nonneg (by positivity) (div_nonneg hq0 (Nat.cast_nonneg j))

theorem w_le_two {q : ℝ} (hq1 : q ≤ 1) {N j : ℕ} (hj0 : 0 < j) (hjN : j < N) :
    1 / ((N : ℝ) - j) + q / j ≤ 2 := by
  have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj0
  have h2 : (j : ℝ) + 1 ≤ N := by exact_mod_cast hjN
  have h3 : 1 / ((N : ℝ) - j) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h4 : q / (j : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  linarith

-- Expansions of the sums in the exact formulas (`w_j = 1 / (N - j) + q / j`).
theorem sum_expand1 (q : ℝ) (i : ℕ) (w : ℕ → ℝ) :
    ∑ j ∈ Ico 1 (i + 1), (1 - q ^ j) * q ^ (i - j) * w j =
      ∑ j ∈ Ico 1 (i + 1), q ^ (i - j) * w j - q ^ i * ∑ j ∈ Ico 1 (i + 1), w j := by
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hji : j ≤ i := by simp at hj; omega
  rw [← pow_mul_pow_sub q hji]
  ring

theorem sum_expand2 (q : ℝ) (i : ℕ) (w : ℕ → ℝ) :
    ∑ j ∈ Ico 1 (i + 1), (1 - q ^ j) ^ 2 * q ^ (i - j) * w j =
      ∑ j ∈ Ico 1 (i + 1), q ^ (i - j) * w j - 2 * q ^ i * ∑ j ∈ Ico 1 (i + 1), w j +
        q ^ i * ∑ j ∈ Ico 1 (i + 1), q ^ j * w j := by
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hji : j ≤ i := by simp at hj; omega
  rw [← pow_mul_pow_sub q hji]
  ring

theorem sum_expand3 (q : ℝ) (i N : ℕ) (w : ℕ → ℝ) :
    ∑ j ∈ Ico (i + 1) N, (1 - q ^ (N - j)) * w j =
      ∑ j ∈ Ico (i + 1) N, w j - ∑ j ∈ Ico (i + 1) N, q ^ (N - j) * w j := by
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem sum_expand4 (q : ℝ) (i N : ℕ) (w : ℕ → ℝ) :
    ∑ j ∈ Ico (i + 1) N, (1 - q ^ (N - j)) * (1 - q ^ j) * w j =
      (1 + q ^ N) * ∑ j ∈ Ico (i + 1) N, w j - ∑ j ∈ Ico (i + 1) N, q ^ (N - j) * w j -
        q ^ i * ∑ j ∈ Ico (i + 1) N, q ^ (j - i) * w j := by
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hij : i ≤ j := by simp at hj; omega
  have hjN : j ≤ N := by simp at hj; omega
  have h1 : q ^ N = q ^ j * q ^ (N - j) := (pow_mul_pow_sub q hjN).symm
  have h2 : q ^ j = q ^ i * q ^ (j - i) := (pow_mul_pow_sub q hij).symm
  rw [h1, h2]
  ring

theorem sum_expand5 (q : ℝ) {i N : ℕ} (hiN : i ≤ N) (w : ℕ → ℝ) :
    ∑ j ∈ Ico 1 (i + 1), (1 - q ^ j) * (1 - q ^ (N - j)) * w j =
      (1 + q ^ N) * ∑ j ∈ Ico 1 (i + 1), w j - ∑ j ∈ Ico 1 (i + 1), q ^ j * w j -
        q ^ (N - i) * ∑ j ∈ Ico 1 (i + 1), q ^ (i - j) * w j := by
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hji : j ≤ i := by simp at hj; omega
  have h1 : q ^ N = q ^ j * q ^ (N - j) := (pow_mul_pow_sub q (hji.trans hiN)).symm
  have h2 : q ^ (N - j) = q ^ (N - i) * q ^ (i - j) := by
    rw [← pow_add]; congr 1; omega
  rw [h1, h2]
  ring

theorem sum_expand6 (q : ℝ) {i N : ℕ} (hiN : i ≤ N) (w : ℕ → ℝ) :
    ∑ j ∈ Ico (i + 1) N, q ^ (j - i) * (1 - q ^ (N - j)) ^ 2 * w j =
      ∑ j ∈ Ico (i + 1) N, q ^ (j - i) * w j - 2 * q ^ (N - i) * ∑ j ∈ Ico (i + 1) N, w j +
        q ^ (N - i) * ∑ j ∈ Ico (i + 1) N, q ^ (N - j) * w j := by
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hij : i ≤ j := by simp at hj; omega
  have hjN : j ≤ N := by simp at hj; omega
  have h2 : q ^ (N - i) = q ^ (j - i) * q ^ (N - j) := by
    rw [← pow_add]; congr 1; omega
  rw [h2]
  ring

-- The unconditional exact formula is the main term up to an exponentially small error.
theorem abs_T_sub_le {q N P W1 W2 Q qi qNi qN e : ℝ} (hq1 : q < 1)
    (hN : 0 ≤ N) (hqi0 : 0 ≤ qi) (hqi : qi ≤ e) (hqNi0 : 0 ≤ qNi) (hqNi : qNi ≤ e)
    (hqNi1 : qNi ≤ 1) (hqN0 : 0 ≤ qN) (hqN : qN ≤ e) (hqNq : qN ≤ q)
    (hP0 : 0 ≤ P) (hP : P ≤ 2 * N) (hW10 : 0 ≤ W1) (hW1 : W1 ≤ 2 * N) (hW20 : 0 ≤ W2)
    (hW2 : W2 ≤ 2 * N) (hQ0 : 0 ≤ Q) (hQ : Q ≤ 2 * N) :
    |N / ((1 - q) * (1 - qN)) * ((1 - qNi) * (P - qi * W1) + (1 - qi) * (W2 - Q)) -
      N / (1 - q) * (P + W2 - Q)| ≤ 6 * N ^ 2 * e / (1 - q) ^ 2 := by
  have h1q : 0 < 1 - q := by linarith
  have h1qN : 0 < 1 - qN := by linarith
  have hid : N / ((1 - q) * (1 - qN)) * ((1 - qNi) * (P - qi * W1) + (1 - qi) * (W2 - Q)) -
      N / (1 - q) * (P + W2 - Q) = N / ((1 - q) * (1 - qN)) *
        (P * (qN - qNi) - (1 - qNi) * qi * W1 + (W2 - Q) * (qN - qi)) := by
    field_simp; ring
  rw [hid]
  have a1 : |P * (qN - qNi)| ≤ 2 * N * e :=
    abs_mul_le_of_le (by rw [abs_of_nonneg hP0]; exact hP)
      (abs_sub_le_of_nonneg_of_le hqN0 hqN hqNi0 hqNi)
  have a2 : |(1 - qNi) * qi * W1| ≤ 1 * e * (2 * N) :=
    abs_mul_le_of_le (abs_mul_le_of_le (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_of_nonneg hqi0]; exact hqi)) (by rw [abs_of_nonneg hW10]; exact hW1)
  have a3 : |(W2 - Q) * (qN - qi)| ≤ 2 * N * e :=
    abs_mul_le_of_le (abs_sub_le_of_nonneg_of_le hW20 hW2 hQ0 hQ)
      (abs_sub_le_of_nonneg_of_le hqN0 hqN hqi0 hqi)
  have hnum : |P * (qN - qNi) - (1 - qNi) * qi * W1 + (W2 - Q) * (qN - qi)| ≤ 6 * N * e := by
    calc _ ≤ |P * (qN - qNi) - (1 - qNi) * qi * W1| + |(W2 - Q) * (qN - qi)| := abs_add_le _ _
      _ ≤ |P * (qN - qNi)| + |(1 - qNi) * qi * W1| + |(W2 - Q) * (qN - qi)| := by
          gcongr; exact abs_sub _ _
      _ ≤ 6 * N * e := by linarith
  have hfac : |N / ((1 - q) * (1 - qN))| ≤ N / (1 - q) ^ 2 := by
    rw [abs_of_nonneg (by positivity), sq]
    gcongr
  calc _ ≤ N / (1 - q) ^ 2 * (6 * N * e) := abs_mul_le_of_le hfac hnum
    _ = 6 * N ^ 2 * e / (1 - q) ^ 2 := by ring

-- The exact formula for `t^N` is the main term up to an exponentially small error.
theorem abs_TA_sub_le {q N P W1 W2 Q U V qi qNi qN e : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hN : 0 ≤ N) (hqi0 : 0 ≤ qi) (hqi : qi ≤ e) (hqiq : qi ≤ q) (hqNi0 : 0 ≤ qNi)
    (hqNi : qNi ≤ e) (hqNi1 : qNi ≤ 1) (hqN0 : 0 ≤ qN) (hqN : qN ≤ e) (hqNq : qN ≤ q)
    (hP0 : 0 ≤ P) (hP : P ≤ 2 * N) (hW10 : 0 ≤ W1) (hW1 : W1 ≤ 2 * N) (hW20 : 0 ≤ W2)
    (hW2 : W2 ≤ 2 * N) (hQ0 : 0 ≤ Q) (hQ : Q ≤ 2 * N) (hU0 : 0 ≤ U) (hU : U ≤ 2 * N)
    (hV0 : 0 ≤ V) (hV : V ≤ 2 * N) :
    |N / ((1 - q) * (1 - qN)) * ((1 - qNi) / (1 - qi) * (P - 2 * qi * W1 + qi * V) +
        ((1 + qN) * W2 - Q - qi * U)) - N / (1 - q) * (P + W2 - Q)| ≤
      14 * N ^ 2 * e / (1 - q) ^ 3 := by
  have h1q : 0 < 1 - q := by linarith
  have h1qN : 0 < 1 - qN := by linarith
  have h1qi : 0 < 1 - qi := by linarith
  set c1 := (1 - qNi) / (1 - qi) with hc1
  have hid : N / ((1 - q) * (1 - qN)) * (c1 * (P - 2 * qi * W1 + qi * V) +
      ((1 + qN) * W2 - Q - qi * U)) - N / (1 - q) * (P + W2 - Q) = N / ((1 - q) * (1 - qN)) *
        ((c1 - 1) * P + c1 * qi * (V - 2 * W1) + qN * W2 - qi * U + qN * (P + W2 - Q)) := by
    field_simp; ring
  rw [hid]
  have hc1b : |c1| ≤ 1 / (1 - q) := by
    rw [hc1, abs_div, abs_of_pos h1qi, abs_of_nonneg (by linarith)]
    rw [div_le_div_iff₀ h1qi h1q]
    nlinarith
  have hc1m : |c1 - 1| ≤ e / (1 - q) := by
    have : c1 - 1 = (qi - qNi) / (1 - qi) := by rw [hc1]; field_simp; ring
    rw [this, abs_div, abs_of_pos h1qi]
    have := abs_sub_le_of_nonneg_of_le hqi0 hqi hqNi0 hqNi
    calc |qi - qNi| / (1 - qi) ≤ e / (1 - qi) := by gcongr
      _ ≤ e / (1 - q) := by
          have he : 0 ≤ e := hqi0.trans hqi
          gcongr
  have he : 0 ≤ e := hqi0.trans hqi
  have a1 : |(c1 - 1) * P| ≤ e / (1 - q) * (2 * N) :=
    abs_mul_le_of_le hc1m (by rw [abs_of_nonneg hP0]; exact hP)
  have a2 : |c1 * qi * (V - 2 * W1)| ≤ 1 / (1 - q) * e * (4 * N) :=
    abs_mul_le_of_le (abs_mul_le_of_le hc1b (by rw [abs_of_nonneg hqi0]; exact hqi))
      (by rw [abs_le]; constructor <;> linarith)
  have a3 : |qN * W2| ≤ e * (2 * N) :=
    abs_mul_le_of_le (by rw [abs_of_nonneg hqN0]; exact hqN) (by rw [abs_of_nonneg hW20]; exact hW2)
  have a4 : |qi * U| ≤ e * (2 * N) :=
    abs_mul_le_of_le (by rw [abs_of_nonneg hqi0]; exact hqi) (by rw [abs_of_nonneg hU0]; exact hU)
  have a5 : |qN * (P + W2 - Q)| ≤ e * (4 * N) :=
    abs_mul_le_of_le (by rw [abs_of_nonneg hqN0]; exact hqN)
      (by rw [abs_le]; constructor <;> linarith)
  have hq1' : 1 ≤ 1 / (1 - q) := by rw [le_div_iff₀ h1q]; linarith
  have hnum : |(c1 - 1) * P + c1 * qi * (V - 2 * W1) + qN * W2 - qi * U + qN * (P + W2 - Q)| ≤
      14 * N * e / (1 - q) := by
    have t1 := abs_add_le ((c1 - 1) * P + c1 * qi * (V - 2 * W1) + qN * W2 - qi * U)
      (qN * (P + W2 - Q))
    have t2 := abs_sub ((c1 - 1) * P + c1 * qi * (V - 2 * W1) + qN * W2) (qi * U)
    have t3 := abs_add_le ((c1 - 1) * P + c1 * qi * (V - 2 * W1)) (qN * W2)
    have t4 := abs_add_le ((c1 - 1) * P) (c1 * qi * (V - 2 * W1))
    have hNe : 0 ≤ N * e := mul_nonneg hN he
    have h14 : e / (1 - q) * (2 * N) + 1 / (1 - q) * e * (4 * N) + e * (2 * N) + e * (2 * N) +
        e * (4 * N) ≤ 14 * N * e / (1 - q) := by
      have h8 : e * (8 * N) ≤ 8 * N * e / (1 - q) := by
        rw [le_div_iff₀ h1q]; nlinarith
      have h6 : e / (1 - q) * (2 * N) + 1 / (1 - q) * e * (4 * N) = 6 * N * e / (1 - q) := by
        field_simp; ring
      have h3 : e * (2 * N) + e * (2 * N) + e * (4 * N) = e * (8 * N) := by ring
      have h14' : 6 * N * e / (1 - q) + 8 * N * e / (1 - q) = 14 * N * e / (1 - q) := by ring
      linarith
    linarith
  have hfac : |N / ((1 - q) * (1 - qN))| ≤ N / (1 - q) ^ 2 := by
    rw [abs_of_nonneg (by positivity), sq]
    gcongr
  calc _ ≤ N / (1 - q) ^ 2 * (14 * N * e / (1 - q)) := abs_mul_le_of_le hfac hnum
    _ = 14 * N ^ 2 * e / (1 - q) ^ 3 := by field_simp

-- The exact formula for `t^0` is the main term up to an exponentially small error.
theorem abs_TB_sub_le {q N P W1 W2 Q U V qi qNi qN e : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hN : 0 ≤ N) (hqi0 : 0 ≤ qi) (hqi : qi ≤ e) (hqi1 : qi ≤ 1) (hqNi0 : 0 ≤ qNi)
    (hqNi : qNi ≤ e) (hqNiq : qNi ≤ q) (hqN0 : 0 ≤ qN) (hqN : qN ≤ e) (hqNq : qN ≤ q)
    (hP0 : 0 ≤ P) (hP : P ≤ 2 * N) (hW10 : 0 ≤ W1) (hW1 : W1 ≤ 2 * N) (hW20 : 0 ≤ W2)
    (hW2 : W2 ≤ 2 * N) (hQ0 : 0 ≤ Q) (hQ : Q ≤ 2 * N) (hU0 : 0 ≤ U) (hU : U ≤ 2 * N)
    (hV0 : 0 ≤ V) (hV : V ≤ 2 * N) :
    |N / ((1 - q) * (1 - qN)) * ((1 + qN) * W1 - V - qNi * P +
        (1 - qi) / (1 - qNi) * (U - 2 * qNi * W2 + qNi * Q)) - N / (1 - q) * (W1 - V + U)| ≤
      14 * N ^ 2 * e / (1 - q) ^ 3 := by
  have h1q : 0 < 1 - q := by linarith
  have h1qN : 0 < 1 - qN := by linarith
  have h1qNi : 0 < 1 - qNi := by linarith
  set c2 := (1 - qi) / (1 - qNi) with hc2
  have hid : N / ((1 - q) * (1 - qN)) * ((1 + qN) * W1 - V - qNi * P +
      c2 * (U - 2 * qNi * W2 + qNi * Q)) - N / (1 - q) * (W1 - V + U) =
      N / ((1 - q) * (1 - qN)) * (qN * W1 - qNi * P + (c2 - 1) * U + c2 * qNi * (Q - 2 * W2) +
        qN * (W1 - V + U)) := by
    field_simp; ring
  rw [hid]
  have hc2b : |c2| ≤ 1 / (1 - q) := by
    rw [hc2, abs_div, abs_of_pos h1qNi, abs_of_nonneg (by linarith)]
    rw [div_le_div_iff₀ h1qNi h1q]
    nlinarith
  have he : 0 ≤ e := hqi0.trans hqi
  have hc2m : |c2 - 1| ≤ e / (1 - q) := by
    have : c2 - 1 = (qNi - qi) / (1 - qNi) := by rw [hc2]; field_simp; ring
    rw [this, abs_div, abs_of_pos h1qNi]
    have := abs_sub_le_of_nonneg_of_le hqNi0 hqNi hqi0 hqi
    calc |qNi - qi| / (1 - qNi) ≤ e / (1 - qNi) := by gcongr
      _ ≤ e / (1 - q) := by gcongr
  have a1 : |qN * W1| ≤ e * (2 * N) :=
    abs_mul_le_of_le (by rw [abs_of_nonneg hqN0]; exact hqN) (by rw [abs_of_nonneg hW10]; exact hW1)
  have a2 : |qNi * P| ≤ e * (2 * N) :=
    abs_mul_le_of_le (by rw [abs_of_nonneg hqNi0]; exact hqNi) (by rw [abs_of_nonneg hP0]; exact hP)
  have a3 : |(c2 - 1) * U| ≤ e / (1 - q) * (2 * N) :=
    abs_mul_le_of_le hc2m (by rw [abs_of_nonneg hU0]; exact hU)
  have a4 : |c2 * qNi * (Q - 2 * W2)| ≤ 1 / (1 - q) * e * (4 * N) :=
    abs_mul_le_of_le (abs_mul_le_of_le hc2b (by rw [abs_of_nonneg hqNi0]; exact hqNi))
      (by rw [abs_le]; constructor <;> linarith)
  have a5 : |qN * (W1 - V + U)| ≤ e * (4 * N) :=
    abs_mul_le_of_le (by rw [abs_of_nonneg hqN0]; exact hqN)
      (by rw [abs_le]; constructor <;> linarith)
  have hnum : |qN * W1 - qNi * P + (c2 - 1) * U + c2 * qNi * (Q - 2 * W2) + qN * (W1 - V + U)| ≤
      14 * N * e / (1 - q) := by
    have t1 := abs_add_le (qN * W1 - qNi * P + (c2 - 1) * U + c2 * qNi * (Q - 2 * W2))
      (qN * (W1 - V + U))
    have t2 := abs_add_le (qN * W1 - qNi * P + (c2 - 1) * U) (c2 * qNi * (Q - 2 * W2))
    have t3 := abs_add_le (qN * W1 - qNi * P) ((c2 - 1) * U)
    have t4 := abs_sub (qN * W1) (qNi * P)
    have hNe : 0 ≤ N * e := mul_nonneg hN he
    have h14 : e * (2 * N) + e * (2 * N) + e / (1 - q) * (2 * N) + 1 / (1 - q) * e * (4 * N) +
        e * (4 * N) ≤ 14 * N * e / (1 - q) := by
      have h8 : e * (8 * N) ≤ 8 * N * e / (1 - q) := by
        rw [le_div_iff₀ h1q]; nlinarith
      have h6 : e / (1 - q) * (2 * N) + 1 / (1 - q) * e * (4 * N) = 6 * N * e / (1 - q) := by
        field_simp; ring
      have h3 : e * (2 * N) + e * (2 * N) + e * (4 * N) = e * (8 * N) := by ring
      have h14' : 6 * N * e / (1 - q) + 8 * N * e / (1 - q) = 14 * N * e / (1 - q) := by ring
      linarith
    linarith
  have hfac : |N / ((1 - q) * (1 - qN))| ≤ N / (1 - q) ^ 2 := by
    rw [abs_of_nonneg (by positivity), sq]
    gcongr
  calc _ ≤ N / (1 - q) ^ 2 * (14 * N * e / (1 - q)) := abs_mul_le_of_le hfac hnum
    _ = 14 * N ^ 2 * e / (1 - q) ^ 3 := by field_simp

-- `∑_{j=1}^{i} w_j = H_{N-1} - H_{N-1-i} + q H_i` and
-- `∑_{j=i+1}^{N-1} w_j = H_{N-1-i} + q (H_{N-1} - H_i)`.
theorem sum_w_low (q : ℝ) {N i : ℕ} (hiN : i < N) :
    ∑ j ∈ Ico 1 (i + 1), (1 / ((N : ℝ) - j) + q / j) =
      (harmonic (N - 1) - harmonic (N - 1 - i) : ℝ) + q * harmonic i := by
  rw [sum_add_distrib, sum_Ico_succ_one_div_sub_eq hiN]
  have h := sum_Ico_one_div_eq_harmonic (i + 1)
  simp only [Nat.add_sub_cancel] at h
  rw [← h, mul_sum]
  congr 1
  exact sum_congr rfl fun j _ => by ring

theorem sum_w_high (q : ℝ) {N i : ℕ} (hiN : i < N) :
    ∑ j ∈ Ico (i + 1) N, (1 / ((N : ℝ) - j) + q / j) =
      (harmonic (N - 1 - i) : ℝ) + q * (harmonic (N - 1) - harmonic i) := by
  rw [sum_add_distrib]
  have h1 : ∑ j ∈ Ico (i + 1) N, 1 / ((N : ℝ) - j) = harmonic (N - 1 - i) := by
    have hr := sum_Ico_reflect_top hiN.le (fun k => 1 / (k : ℝ))
    rw [sum_Ico_one_div_eq_harmonic, show N - i - 1 = N - 1 - i by omega] at hr
    rw [← hr]
    refine sum_congr rfl fun j hj => ?_
    have hjN : j ≤ N := by simp at hj; omega
    simp only [Nat.cast_sub hjN]
  have h2 : ∑ j ∈ Ico (i + 1) N, q / (j : ℝ) = q * (harmonic (N - 1) - harmonic i) := by
    have hc := Finset.sum_Ico_consecutive (fun j => 1 / (j : ℝ)) (show 1 ≤ i + 1 by omega)
      (show i + 1 ≤ N by omega)
    have hlow := sum_Ico_one_div_eq_harmonic (i + 1)
    have hall := sum_Ico_one_div_eq_harmonic N
    simp only [Nat.add_sub_cancel] at hlow
    have hhigh : ∑ j ∈ Ico (i + 1) N, 1 / (j : ℝ) = harmonic (N - 1) - harmonic i := by
      linarith
    rw [hhigh.symm, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [h1, h2]

-- The exponentially small factors for `N = m b`, `i = m a`: `q ^ i`, `q ^ (N - i)` and `q ^ N`
-- are at most `ρ ^ m`, `ρ = q ^ min a (b - a)`.
theorem pow_le_rho {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {a b m : ℕ} (hab : a < b) :
    q ^ (m * a) ≤ (q ^ min a (b - a)) ^ m ∧ q ^ (m * b - m * a) ≤ (q ^ min a (b - a)) ^ m ∧
      q ^ (m * b) ≤ (q ^ min a (b - a)) ^ m := by
  have key : ∀ c, min a (b - a) ≤ c → q ^ (m * c) ≤ (q ^ min a (b - a)) ^ m := by
    intro c hc
    rw [pow_mul']
    exact pow_le_pow_left₀ (pow_nonneg hq0 _) (pow_le_pow_of_le_one hq0 hq1 hc) m
  refine ⟨key a (min_le_left _ _), ?_, key b (by omega)⟩
  rw [← Nat.mul_sub]
  exact key (b - a) (min_le_right _ _)

-- The errors of the asymptotic expansions of the sums and harmonic numbers, for `N = m b`,
-- `i = m a`, all at most `E = ρ ^ m / (1 - q) + (2 K + 1) / m²`.
theorem fixed_errors {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b m : ℕ} (ha : 0 < a) (hab : a < b)
    (hm : 1 ≤ m) {E : ℝ}
    (hE : (q ^ min a (b - a)) ^ m / (1 - q) + (2 * Real.sqGeomSum q + 1) / (m : ℝ) ^ 2 ≤ E) :
    |∑ j ∈ Ico 1 (m * a + 1), q ^ (m * a - j) / (((m * b : ℕ) : ℝ) - j) -
        1 / ((1 - q) * (((m * b : ℕ) : ℝ) - (m * a : ℕ)))| ≤ E ∧
    |∑ j ∈ Ico 1 (m * a + 1), q ^ (m * a - j) / (j : ℝ) - 1 / ((1 - q) * ((m * a : ℕ) : ℝ))| ≤ E ∧
    |∑ j ∈ Ico (m * a + 1) (m * b), q ^ (j - m * a) / (((m * b : ℕ) : ℝ) - j) -
        q / ((1 - q) * (((m * b : ℕ) : ℝ) - (m * a : ℕ)))| ≤ E ∧
    |∑ j ∈ Ico (m * a + 1) (m * b), q ^ (j - m * a) / (j : ℝ) -
        q / ((1 - q) * ((m * a : ℕ) : ℝ))| ≤ E ∧
    |∑ j ∈ Ico (m * a + 1) (m * b), q ^ (m * b - j) / (((m * b : ℕ) : ℝ) - j) + log (1 - q)| ≤ E ∧
    |∑ j ∈ Ico (m * a + 1) (m * b), q ^ (m * b - j) / (j : ℝ) -
        q / ((1 - q) * ((m * b : ℕ) : ℝ))| ≤ E ∧
    |∑ j ∈ Ico 1 (m * a + 1), q ^ j / (((m * b : ℕ) : ℝ) - j) -
        q / ((1 - q) * ((m * b : ℕ) : ℝ))| ≤ E ∧
    |∑ j ∈ Ico 1 (m * a + 1), q ^ j / (j : ℝ) + log (1 - q)| ≤ E ∧
    |(harmonic (m * b) : ℝ) - log ((m * b : ℕ) : ℝ) - eulerMascheroniConstant -
        1 / (2 * ((m * b : ℕ) : ℝ))| ≤ E ∧
    |(harmonic (m * b - m * a) : ℝ) - log ((m * b - m * a : ℕ) : ℝ) - eulerMascheroniConstant -
        1 / (2 * ((m * b - m * a : ℕ) : ℝ))| ≤ E ∧
    |(harmonic (m * a) : ℝ) - log ((m * a : ℕ) : ℝ) - eulerMascheroniConstant -
        1 / (2 * ((m * a : ℕ) : ℝ))| ≤ E := by
  set N := m * b with hN
  set i := m * a with hi
  have h1q : 0 < 1 - q := by linarith
  have hiN : i < N := Nat.mul_lt_mul_of_pos_left hab (by omega)
  have hi1 : 1 ≤ i := Nat.mul_pos (by omega) ha
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hK0 := Real.sqGeomSum_nonneg hq0.le
  obtain ⟨hqi, hqNi, -⟩ := pow_le_rho hq0.le hq1.le (m := m) hab
  set ρm := (q ^ min a (b - a)) ^ m
  have hρm0 : 0 ≤ ρm := by positivity
  -- `N`, `i` and `N - i` are at least `m`.
  have hNm : (m : ℝ) ≤ N := by
    rw [hN]; push_cast
    have : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    nlinarith
  have him : (m : ℝ) ≤ i := by
    rw [hi]; push_cast
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    nlinarith
  have hNim : (m : ℝ) ≤ (N : ℝ) - i := by
    have h := Nat.mul_sub m b a
    have hba : 1 ≤ b - a := by omega
    have : ((N - i : ℕ) : ℝ) = (N : ℝ) - i := Nat.cast_sub hiN.le
    rw [← this, hN, hi, ← h]; push_cast
    have : (1 : ℝ) ≤ ((b - a : ℕ) : ℝ) := by exact_mod_cast hba
    nlinarith
  have hNiNat : ((N - i : ℕ) : ℝ) = (N : ℝ) - i := Nat.cast_sub hiN.le
  -- generic estimates
  have inv_le : ∀ {M : ℝ}, (m : ℝ) ≤ M → 1 / M ≤ 1 := fun {M} hM => by
    rw [div_le_one (by linarith)]; linarith
  have inv_sq_le : ∀ {M : ℝ}, (m : ℝ) ≤ M → 1 / M ^ 2 ≤ 1 / (m : ℝ) ^ 2 := fun {M} hM => by
    have : (0 : ℝ) < m := by linarith
    gcongr
  have small : ∀ {M t : ℝ}, (m : ℝ) ≤ M → 0 ≤ t → t ≤ ρm →
      t / ((1 - q) * M) ≤ ρm / (1 - q) := fun {M t} hM ht0 ht => by
    have hM0 : 0 < M := by linarith
    rw [div_le_div_iff₀ (by positivity) h1q]
    have : t * (1 - q) ≤ ρm * ((1 - q) * M) := by
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ M by linarith) h1q.le
      nlinarith
    linarith
  have hE1 : ρm / (1 - q) + 2 * Real.sqGeomSum q / (m : ℝ) ^ 2 ≤ E := by
    have : 2 * Real.sqGeomSum q / (m : ℝ) ^ 2 ≤ (2 * Real.sqGeomSum q + 1) / (m : ℝ) ^ 2 := by
      gcongr; linarith
    linarith
  have hE2 : ρm / (1 - q) ≤ E := by
    have : 0 ≤ (2 * Real.sqGeomSum q + 1) / (m : ℝ) ^ 2 := by positivity
    linarith
  have hE3 : 1 / (m : ℝ) ^ 2 ≤ E := by
    have : 1 / (m : ℝ) ^ 2 ≤ (2 * Real.sqGeomSum q + 1) / (m : ℝ) ^ 2 := by gcongr; linarith
    have : 0 ≤ ρm / (1 - q) := by positivity
    linarith
  have hqi0 : 0 ≤ q ^ i := pow_nonneg hq0.le _
  have hqNi0 : 0 ≤ q ^ (N - i) := pow_nonneg hq0.le _
  have hqi1 : q ^ (i + 1) ≤ ρm := (pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_succ i)).trans hqi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- α
    have h := abs_sum_low_pow_div_sub_le hq0.le hq1 hiN
    have h2 : Real.sqGeomSum q / ((N : ℝ) - i) ^ 2 ≤ 2 * Real.sqGeomSum q / (m : ℝ) ^ 2 := by
      have hm0 : (0 : ℝ) < m := by linarith
      calc Real.sqGeomSum q / ((N : ℝ) - i) ^ 2 ≤ Real.sqGeomSum q / (m : ℝ) ^ 2 := by gcongr
        _ ≤ 2 * Real.sqGeomSum q / (m : ℝ) ^ 2 := by gcongr; linarith
    linarith [small hNim hqi0 hqi]
  · -- β
    have h := abs_sum_low_pow_div_le hq0.le hq1 hi1
    have h2 : 2 * Real.sqGeomSum q / (i : ℝ) ^ 2 ≤ 2 * Real.sqGeomSum q / (m : ℝ) ^ 2 := by
      have hm0 : (0 : ℝ) < m := by linarith
      gcongr
    linarith [small him hqi0 hqi]
  · -- γ
    have h := abs_sum_high_pow_div_sub_le hq0.le hq1 hiN
    have h2 : 2 * Real.sqGeomSum q / ((N : ℝ) - i) ^ 2 ≤ 2 * Real.sqGeomSum q / (m : ℝ) ^ 2 := by
      have hm0 : (0 : ℝ) < m := by linarith
      gcongr
    linarith [small hNim hqNi0 hqNi]
  · -- δ
    have h := abs_sum_high_pow_div_le hq0.le hq1 hi1 hiN
    have h2 : Real.sqGeomSum q / (i : ℝ) ^ 2 ≤ 2 * Real.sqGeomSum q / (m : ℝ) ^ 2 := by
      have hm0 : (0 : ℝ) < m := by linarith
      calc Real.sqGeomSum q / (i : ℝ) ^ 2 ≤ Real.sqGeomSum q / (m : ℝ) ^ 2 := by gcongr
        _ ≤ 2 * Real.sqGeomSum q / (m : ℝ) ^ 2 := by gcongr; linarith
    linarith [small him hqNi0 hqNi]
  · -- ε
    have h := abs_sum_high_pow_top_div_sub_add_log_le hq0.le hq1 hiN
    have : q ^ (N - i) / (1 - q) ≤ ρm / (1 - q) := by gcongr
    linarith
  · -- ζ
    have h := abs_sum_high_pow_top_div_le hq0.le hq1 hiN
    have h2 : 2 * Real.sqGeomSum q / (N : ℝ) ^ 2 ≤ 2 * Real.sqGeomSum q / (m : ℝ) ^ 2 := by
      have hm0 : (0 : ℝ) < m := by linarith
      gcongr
    linarith [small hNm hqNi0 hqNi]
  · -- η
    have h := abs_sum_low_pow_self_div_sub_le hq0.le hq1 hiN
    have h2 : 2 * Real.sqGeomSum q / (N : ℝ) ^ 2 ≤ 2 * Real.sqGeomSum q / (m : ℝ) ^ 2 := by
      have hm0 : (0 : ℝ) < m := by linarith
      gcongr
    linarith [small hNm (pow_nonneg hq0.le _) hqi1]
  · -- θ
    have h := abs_sum_low_pow_self_div_add_log_le hq0.le hq1 i
    have : q ^ (i + 1) / (1 - q) ≤ ρm / (1 - q) := by gcongr
    linarith
  · -- harmonic at `N`
    have h := Real.abs_harmonic_sub_log_sub_eulerMascheroniConstant_sub_le (n := N) (by omega)
    have : 1 / (N : ℝ) ^ 2 ≤ 1 / (m : ℝ) ^ 2 := inv_sq_le hNm
    linarith
  · -- harmonic at `N - i`
    have h := Real.abs_harmonic_sub_log_sub_eulerMascheroniConstant_sub_le (n := N - i)
      (by omega)
    have : 1 / ((N - i : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) ^ 2 := by rw [hNiNat]; exact inv_sq_le hNim
    linarith
  · -- harmonic at `i`
    have h := Real.abs_harmonic_sub_log_sub_eulerMascheroniConstant_sub_le (n := i) hi1
    have : 1 / (i : ℝ) ^ 2 ≤ 1 / (m : ℝ) ^ 2 := inv_sq_le him
    linarith

-- Splitting `∑ g_j w_j` into the parts with `1 / (N - j)` and with `q / j`.
theorem sum_mul_w (s : Finset ℕ) (g : ℕ → ℝ) (N : ℕ) (q : ℝ) :
    ∑ j ∈ s, g j * (1 / ((N : ℝ) - j) + q / j) =
      ∑ j ∈ s, g j / ((N : ℝ) - j) + q * ∑ j ∈ s, g j / (j : ℝ) := by
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

-- Bounds `0 ≤ ∑_{j ∈ s} g_j w_j ≤ 2 N` for `s ⊆ [1, N)` and `0 ≤ g_j ≤ 1`.
theorem sum_mul_w_bounds {s : Finset ℕ} {N : ℕ} (hs : s ⊆ Ico 1 N) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) {g : ℕ → ℝ} (hg0 : ∀ j ∈ s, 0 ≤ g j) (hg1 : ∀ j ∈ s, g j ≤ 1) :
    0 ≤ ∑ j ∈ s, g j * (1 / ((N : ℝ) - j) + q / j) ∧
      ∑ j ∈ s, g j * (1 / ((N : ℝ) - j) + q / j) ≤ 2 * N := by
  have hmem : ∀ j ∈ s, 0 < j ∧ j < N := fun j hj => by
    have := hs hj; simp at this; omega
  constructor
  · exact sum_nonneg fun j hj => mul_nonneg (hg0 j hj) (w_nonneg hq0 (hmem j hj).2)
  · refine sum_le_of_subset_Ico hs (by norm_num) fun j hj => ?_
    have hw0 := w_nonneg hq0 (N := N) (hmem j hj).2
    have hw2 := w_le_two (N := N) hq1 (hmem j hj).1 (hmem j hj).2
    nlinarith [hg0 j hj, hg1 j hj]

-- The algebraic identity behind the expansion of `t^N_{N x}` (`i = N x`).
theorem fixedA_identity {q N i x α β HM HN Hi ε ζ g LN L1x Lx L1q : ℝ} (hq0 : q ≠ 0)
    (hq1 : 1 - q ≠ 0) (hN : N ≠ 0) (hx0 : x ≠ 0) (hx1 : 1 - x ≠ 0) (hi : i = N * x) :
    N / (1 - q) * ((α + q * β) + ((HM - 1 / (N - i)) + q * ((HN - 1 / N) - Hi)) -
        (ε + q * ζ)) -
      (q⁻¹ / (q⁻¹ - 1) * N * LN + q⁻¹ / (q⁻¹ - 1) * N * (g + L1q + L1x - q * Lx) +
        (q⁻¹ + 1) / (2 * (q⁻¹ - 1) ^ 2) * (q⁻¹ / (1 - x) + 1 / x - 1)) =
    N / (1 - q) * ((α - 1 / ((1 - q) * (N - i))) + q * (β - 1 / ((1 - q) * i)) +
      (HM - (LN + L1x) - g - 1 / (2 * (N - i))) + q * (HN - LN - g - 1 / (2 * N)) -
      q * (Hi - (LN + Lx) - g - 1 / (2 * i)) - (ε + L1q) - q * (ζ - q / ((1 - q) * N))) := by
  subst hi
  have hq1' : q ≠ 1 := fun h => hq1 (by rw [h]; ring)
  have hqm : q⁻¹ - 1 ≠ 0 := by
    intro h
    have : q⁻¹ = 1 := by linarith
    exact hq1' (inv_eq_one.mp this)
  have hNx : N - N * x ≠ 0 := by
    rw [← mul_one_sub]; exact mul_ne_zero hN hx1
  have hNx' : N * x ≠ 0 := mul_ne_zero hN hx0
  field_simp
  ring

-- The final inequality behind the fixed-fraction asymptotics.
theorem fixed_final_ineq {q m b ρ K : ℝ} (h1q : 0 < 1 - q) (hm : 1 ≤ m) (hb : 0 ≤ b)
    (hρ : 0 ≤ ρ) (hK : 0 ≤ K) :
    14 * (m * b) ^ 2 * ρ / (1 - q) ^ 3 + 7 * (m * b) * (ρ / (1 - q) + (2 * K + 1) / m ^ 2) /
        (1 - q) ≤
      7 * b * (2 * K + 1) / (1 - q) * m⁻¹ + (14 * b ^ 2 / (1 - q) ^ 3 + 7 * b / (1 - q) ^ 2) *
        (m ^ 2 * ρ) := by
  have hm0 : 0 < m := by linarith
  have hm2 : m ≤ m ^ 2 := by nlinarith
  have hmm : m * ρ ≤ m ^ 2 * ρ := mul_le_mul_of_nonneg_right hm2 hρ
  have hc : 0 ≤ 7 * b / (1 - q) ^ 2 := by positivity
  have h1 : 7 * (m * b) * (ρ / (1 - q) + (2 * K + 1) / m ^ 2) / (1 - q) =
      7 * b / (1 - q) ^ 2 * (m * ρ) + 7 * b * (2 * K + 1) / (1 - q) * m⁻¹ := by
    field_simp
  have h2 : 14 * (m * b) ^ 2 * ρ / (1 - q) ^ 3 = 14 * b ^ 2 / (1 - q) ^ 3 * (m ^ 2 * ρ) := by
    ring
  rw [h1, h2]
  nlinarith [mul_le_mul_of_nonneg_left hmm hc]

-- The algebraic identity behind the expansion of `t^0_{N x}` (`i = N x`).
theorem fixedB_identity {q N i x HM HN Hi η θ γ' δ g LN L1x Lx L1q : ℝ} (hq0 : q ≠ 0)
    (hq1 : 1 - q ≠ 0) (hN : N ≠ 0) (hx0 : x ≠ 0) (hx1 : 1 - x ≠ 0) (hi : i = N * x) :
    N / (1 - q) * (((HN - 1 / N) - (HM - 1 / (N - i)) + q * Hi) - (η + q * θ) +
        (γ' + q * δ)) -
      (1 / (q⁻¹ - 1) * N * LN + 1 / (q⁻¹ - 1) * N * (g + L1q - q⁻¹ * L1x + Lx) +
        q⁻¹ * (q⁻¹ + 1) / (2 * (q⁻¹ - 1) ^ 2) * (1 / (1 - x) + 1 / (q⁻¹ * x) - 1)) =
    N / (1 - q) * ((HN - LN - g - 1 / (2 * N)) - (HM - (LN + L1x) - g - 1 / (2 * (N - i))) +
      q * (Hi - (LN + Lx) - g - 1 / (2 * i)) - (η - q / ((1 - q) * N)) - q * (θ + L1q) +
      (γ' - q / ((1 - q) * (N - i))) + q * (δ - q / ((1 - q) * i))) := by
  subst hi
  have hq1' : q ≠ 1 := fun h => hq1 (by rw [h]; ring)
  have hqm : q⁻¹ - 1 ≠ 0 := by
    intro h
    have : q⁻¹ = 1 := by linarith
    exact hq1' (inv_eq_one.mp this)
  have hNx : N - N * x ≠ 0 := by
    rw [← mul_one_sub]; exact mul_ne_zero hN hx1
  have hNx' : N * x ≠ 0 := mul_ne_zero hN hx0
  field_simp
  ring

-- Shared facts for `N = m b`, `i = m a`.
theorem fixed_setup {a b m : ℕ} (ha : 0 < a) (hab : a < b) (hm : 1 ≤ m) :
    0 < m * a ∧ m * a < m * b ∧ (0 : ℝ) < ((m * b : ℕ) : ℝ) - (m * a : ℕ) ∧
      (0 : ℝ) < ((m * a : ℕ) : ℝ) ∧ (0 : ℝ) < ((m * b : ℕ) : ℝ) ∧
      log (((m * b : ℕ) : ℝ) - (m * a : ℕ)) = log ((m * b : ℕ) : ℝ) + log (1 - (a : ℝ) / b) ∧
      log ((m * a : ℕ) : ℝ) = log ((m * b : ℕ) : ℝ) + log ((a : ℝ) / b) ∧
      ((m * a : ℕ) : ℝ) = ((m * b : ℕ) : ℝ) * ((a : ℝ) / b) ∧ (a : ℝ) / b ≠ 0 ∧
      1 - (a : ℝ) / b ≠ 0 := by
  have hi0 : 0 < m * a := Nat.mul_pos (by omega) ha
  have hiN : m * a < m * b := Nat.mul_lt_mul_of_pos_left hab (by omega)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hab1 : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
  have hb0 : (b : ℝ) ≠ 0 := by linarith
  have ha0 : (a : ℝ) ≠ 0 := by linarith
  have hNR : ((m * b : ℕ) : ℝ) = m * b := by push_cast; ring
  have hiR : ((m * a : ℕ) : ℝ) = m * a := by push_cast; ring
  have hN0 : (0 : ℝ) < ((m * b : ℕ) : ℝ) := by rw [hNR]; positivity
  have hx1 : 1 - (a : ℝ) / b ≠ 0 := by
    rw [one_sub_div hb0]; exact div_ne_zero (by linarith) hb0
  have hx1' : 0 < 1 - (a : ℝ) / b := by
    have : (a : ℝ) / b < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hix : ((m * a : ℕ) : ℝ) = ((m * b : ℕ) : ℝ) * ((a : ℝ) / b) := by
    rw [hNR, hiR]; field_simp
  refine ⟨hi0, hiN, by rw [hNR, hiR]; nlinarith, by rw [hiR]; positivity, hN0, ?_, ?_, hix,
    div_ne_zero ha0 hb0, hx1⟩
  · rw [← log_mul hN0.ne' hx1'.ne']
    congr 1
    rw [hix]; ring
  · rw [← log_mul hN0.ne' (by positivity), hix]

-- The main term of `t^N_{N x}` and of `t_{N x}` against the expansion of the page.
theorem abs_mainA_sub_le {r : ℝ} (hr : 1 < r) {a b m : ℕ} (ha : 0 < a) (hab : a < b)
    (hm : 1 ≤ m) :
    |((m * b : ℕ) : ℝ) / (1 - r⁻¹) *
        (∑ j ∈ Ico 1 (m * a + 1), r⁻¹ ^ (m * a - j) * (1 / (((m * b : ℕ) : ℝ) - j) + r⁻¹ / j) +
          ∑ j ∈ Ico (m * a + 1) (m * b), (1 / (((m * b : ℕ) : ℝ) - j) + r⁻¹ / j) -
          ∑ j ∈ Ico (m * a + 1) (m * b),
            r⁻¹ ^ (m * b - j) * (1 / (((m * b : ℕ) : ℝ) - j) + r⁻¹ / j)) -
      (r / (r - 1) * ((m * b : ℕ) : ℝ) * log ((m * b : ℕ) : ℝ) +
        r / (r - 1) * ((m * b : ℕ) : ℝ) * (eulerMascheroniConstant + log (1 - 1 / r) +
          log (1 - (a : ℝ) / b) - 1 / r * log ((a : ℝ) / b)) +
        (r + 1) / (2 * (r - 1) ^ 2) * (r / (1 - (a : ℝ) / b) + 1 / ((a : ℝ) / b) - 1))| ≤
      7 * ((m * b : ℕ) : ℝ) * ((r⁻¹ ^ min a (b - a)) ^ m / (1 - r⁻¹) +
        (2 * Real.sqGeomSum r⁻¹ + 1) / (m : ℝ) ^ 2) / (1 - r⁻¹) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hq0 : 0 < r⁻¹ := inv_pos.2 hr0
  have hq1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  obtain ⟨hi0, hiN, hNi0, hi0', hN0, hlogNi, hlogi, hix, hx0, hx1⟩ := fixed_setup ha hab hm
  obtain ⟨eα, eβ, -, -, eε, eζ, -, -, eHN, eHM, eHi⟩ := fixed_errors hq0 hq1 ha hab hm le_rfl
  have hrq : r = r⁻¹⁻¹ := (inv_inv r).symm
  set q := r⁻¹ with hq
  have h1q : 0 < 1 - q := by linarith
  set E := (q ^ min a (b - a)) ^ m / (1 - q) + (2 * Real.sqGeomSum q + 1) / (m : ℝ) ^ 2 with hE
  set N := m * b with hN
  set i := m * a with hi
  have hNiNat : ((N - i : ℕ) : ℝ) = (N : ℝ) - i := Nat.cast_sub hiN.le
  rw [hNiNat] at eHM
  have hP := sum_mul_w (Ico 1 (i + 1)) (fun j => q ^ (i - j)) N q
  have hQ := sum_mul_w (Ico (i + 1) N) (fun j => q ^ (N - j)) N q
  have hW2 := sum_w_high q hiN
  have hpN : (harmonic (N - 1) : ℝ) = harmonic N - 1 / N := by
    obtain ⟨k, hk⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    rw [hk]; simp [harmonic_succ]
  have hpM : (harmonic (N - 1 - i) : ℝ) = harmonic (N - i) - 1 / ((N : ℝ) - i) := by
    obtain ⟨k, hk⟩ : ∃ k, N - i = k + 1 := ⟨N - i - 1, by omega⟩
    rw [show N - 1 - i = k by omega, ← hNiNat, hk]; simp [harmonic_succ]
  set α := ∑ j ∈ Ico 1 (i + 1), q ^ (i - j) / ((N : ℝ) - j)
  set β := ∑ j ∈ Ico 1 (i + 1), q ^ (i - j) / (j : ℝ)
  set ε := ∑ j ∈ Ico (i + 1) N, q ^ (N - j) / ((N : ℝ) - j)
  set ζ := ∑ j ∈ Ico (i + 1) N, q ^ (N - j) / (j : ℝ)
  have hq_inv : 1 / q⁻¹ = q := by rw [one_div]; exact inv_inv q
  rw [hP, hQ, hW2, hpN, hpM, hrq, hq_inv,
    fixedA_identity hq0.ne' h1q.ne' hN0.ne' hx0 hx1 hix, ← hlogNi, ← hlogi,
    abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) / (1 - q))]
  have hqa : ∀ {x : ℝ}, |x| ≤ E → |q * x| ≤ E := fun {x} hx => by
    rw [abs_mul, abs_of_pos hq0]
    calc q * |x| ≤ 1 * |x| := by gcongr
      _ ≤ E := by linarith
  have b1 := abs_le.mp eα
  have b2 := abs_le.mp (hqa eβ)
  have b3 := abs_le.mp eHM
  have b4 := abs_le.mp (hqa eHN)
  have b5 := abs_le.mp (hqa eHi)
  have b6 := abs_le.mp eε
  have b7 := abs_le.mp (hqa eζ)
  have hsum : |(α - 1 / ((1 - q) * ((N : ℝ) - i))) + q * (β - 1 / ((1 - q) * (i : ℝ))) +
        ((harmonic (N - i) : ℝ) - log ((N : ℝ) - i) - eulerMascheroniConstant -
          1 / (2 * ((N : ℝ) - i))) +
        q * ((harmonic N : ℝ) - log (N : ℝ) - eulerMascheroniConstant - 1 / (2 * (N : ℝ))) -
        q * ((harmonic i : ℝ) - log (i : ℝ) - eulerMascheroniConstant - 1 / (2 * (i : ℝ))) -
        (ε + log (1 - q)) - q * (ζ - q / ((1 - q) * (N : ℝ)))| ≤ 7 * E := by
    rw [abs_le]
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2,
      b6.1, b6.2, b7.1, b7.2]
  have h7 := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ (N : ℝ) / (1 - q))
  have h7' : (N : ℝ) / (1 - q) * (7 * E) = 7 * N * E / (1 - q) := by ring
  linarith

-- The main term of `t^0_{N x}` against the expansion of the page.
theorem abs_mainB_sub_le {r : ℝ} (hr : 1 < r) {a b m : ℕ} (ha : 0 < a) (hab : a < b)
    (hm : 1 ≤ m) :
    |((m * b : ℕ) : ℝ) / (1 - r⁻¹) *
        (∑ j ∈ Ico 1 (m * a + 1), (1 / (((m * b : ℕ) : ℝ) - j) + r⁻¹ / j) -
          ∑ j ∈ Ico 1 (m * a + 1), r⁻¹ ^ j * (1 / (((m * b : ℕ) : ℝ) - j) + r⁻¹ / j) +
          ∑ j ∈ Ico (m * a + 1) (m * b),
            r⁻¹ ^ (j - m * a) * (1 / (((m * b : ℕ) : ℝ) - j) + r⁻¹ / j)) -
      (1 / (r - 1) * ((m * b : ℕ) : ℝ) * log ((m * b : ℕ) : ℝ) +
        1 / (r - 1) * ((m * b : ℕ) : ℝ) * (eulerMascheroniConstant + log (1 - 1 / r) -
          r * log (1 - (a : ℝ) / b) + log ((a : ℝ) / b)) +
        r * (r + 1) / (2 * (r - 1) ^ 2) * (1 / (1 - (a : ℝ) / b) + 1 / (r * ((a : ℝ) / b)) - 1))| ≤
      7 * ((m * b : ℕ) : ℝ) * ((r⁻¹ ^ min a (b - a)) ^ m / (1 - r⁻¹) +
        (2 * Real.sqGeomSum r⁻¹ + 1) / (m : ℝ) ^ 2) / (1 - r⁻¹) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hq0 : 0 < r⁻¹ := inv_pos.2 hr0
  have hq1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  obtain ⟨hi0, hiN, hNi0, hi0', hN0, hlogNi, hlogi, hix, hx0, hx1⟩ := fixed_setup ha hab hm
  obtain ⟨-, -, eγ, eδ, -, -, eη, eθ, eHN, eHM, eHi⟩ := fixed_errors hq0 hq1 ha hab hm le_rfl
  have hrq : r = r⁻¹⁻¹ := (inv_inv r).symm
  set q := r⁻¹ with hq
  have h1q : 0 < 1 - q := by linarith
  set E := (q ^ min a (b - a)) ^ m / (1 - q) + (2 * Real.sqGeomSum q + 1) / (m : ℝ) ^ 2 with hE
  set N := m * b with hN
  set i := m * a with hi
  have hNiNat : ((N - i : ℕ) : ℝ) = (N : ℝ) - i := Nat.cast_sub hiN.le
  rw [hNiNat] at eHM
  have hV := sum_mul_w (Ico 1 (i + 1)) (fun j => q ^ j) N q
  have hU := sum_mul_w (Ico (i + 1) N) (fun j => q ^ (j - i)) N q
  have hW1 := sum_w_low q hiN
  have hpN : (harmonic (N - 1) : ℝ) = harmonic N - 1 / N := by
    obtain ⟨k, hk⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    rw [hk]; simp [harmonic_succ]
  have hpM : (harmonic (N - 1 - i) : ℝ) = harmonic (N - i) - 1 / ((N : ℝ) - i) := by
    obtain ⟨k, hk⟩ : ∃ k, N - i = k + 1 := ⟨N - i - 1, by omega⟩
    rw [show N - 1 - i = k by omega, ← hNiNat, hk]; simp [harmonic_succ]
  set η := ∑ j ∈ Ico 1 (i + 1), q ^ j / ((N : ℝ) - j)
  set θ := ∑ j ∈ Ico 1 (i + 1), q ^ j / (j : ℝ)
  set γ' := ∑ j ∈ Ico (i + 1) N, q ^ (j - i) / ((N : ℝ) - j)
  set δ := ∑ j ∈ Ico (i + 1) N, q ^ (j - i) / (j : ℝ)
  have hq_inv : 1 / q⁻¹ = q := by rw [one_div]; exact inv_inv q
  rw [hV, hU, hW1, hpN, hpM, hrq, hq_inv,
    fixedB_identity hq0.ne' h1q.ne' hN0.ne' hx0 hx1 hix, ← hlogNi, ← hlogi,
    abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) / (1 - q))]
  have hqa : ∀ {x : ℝ}, |x| ≤ E → |q * x| ≤ E := fun {x} hx => by
    rw [abs_mul, abs_of_pos hq0]
    calc q * |x| ≤ 1 * |x| := by gcongr
      _ ≤ E := by linarith
  have b1 := abs_le.mp eHN
  have b2 := abs_le.mp eHM
  have b3 := abs_le.mp (hqa eHi)
  have b4 := abs_le.mp eη
  have b5 := abs_le.mp (hqa eθ)
  have b6 := abs_le.mp eγ
  have b7 := abs_le.mp (hqa eδ)
  have hsum : |((harmonic N : ℝ) - log (N : ℝ) - eulerMascheroniConstant - 1 / (2 * (N : ℝ))) -
        ((harmonic (N - i) : ℝ) - log ((N : ℝ) - i) - eulerMascheroniConstant -
          1 / (2 * ((N : ℝ) - i))) +
        q * ((harmonic i : ℝ) - log (i : ℝ) - eulerMascheroniConstant - 1 / (2 * (i : ℝ))) -
        (η - q / ((1 - q) * (N : ℝ))) - q * (θ + log (1 - q)) +
        (γ' - q / ((1 - q) * ((N : ℝ) - i))) + q * (δ - q / ((1 - q) * (i : ℝ)))| ≤ 7 * E := by
    rw [abs_le]
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2,
      b6.1, b6.2, b7.1, b7.2]
  have h7 := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ (N : ℝ) / (1 - q))
  have h7' : (N : ℝ) / (1 - q) * (7 * E) = 7 * N * E / (1 - q) := by ring
  linarith

-- Asymptotics of `t^N_{N x}` for `r > 1`, `x = a / b`, `N = m b`.
theorem isBigO_meanFixationTimeA_fixed {r : ℝ} (hr : 1 < r) {a b : ℕ} (ha : 0 < a)
    (hab : a < b) :
    (fun m : ℕ => meanFixationTimeA (m * b) (zero_lt_one.trans hr) (m * a) -
      (r / (r - 1) * ((m * b : ℕ) : ℝ) * log ((m * b : ℕ) : ℝ) +
        r / (r - 1) * ((m * b : ℕ) : ℝ) * (eulerMascheroniConstant + log (1 - 1 / r) +
          log (1 - (a : ℝ) / b) - 1 / r * log ((a : ℝ) / b)) +
        (r + 1) / (2 * (r - 1) ^ 2) * (r / (1 - (a : ℝ) / b) + 1 / ((a : ℝ) / b) - 1)))
      =O[atTop] (fun m : ℕ => (m : ℝ)⁻¹) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hq0 : 0 < r⁻¹ := inv_pos.2 hr0
  have hq1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  have hρ0 : 0 ≤ r⁻¹ ^ min a (b - a) := by positivity
  have hρ1 : r⁻¹ ^ min a (b - a) < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  have hK0 := Real.sqGeomSum_nonneg hq0.le
  refine Real.isBigO_inv_of_abs_le hρ0 hρ1 2 (7 * b * (2 * Real.sqGeomSum r⁻¹ + 1) / (1 - r⁻¹))
    (14 * (b : ℝ) ^ 2 / (1 - r⁻¹) ^ 3 + 7 * b / (1 - r⁻¹) ^ 2) ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  obtain ⟨hi0, hiN, -, -, hN0, -⟩ := fixed_setup ha hab hm
  obtain ⟨hqi, hqNi, hqN⟩ := pow_le_rho hq0.le hq1.le (m := m) hab
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1q : 0 < 1 - r⁻¹ := by linarith
  have hmain := abs_mainA_sub_le hr ha hab hm
  rw [meanFixationTimeA_eq hr0 hr.ne' hi0 hiN]
  set q := r⁻¹ with hq
  set ρm := (q ^ min a (b - a)) ^ m with hρm
  set N := m * b with hN
  set i := m * a with hi
  have hsub_low : Ico 1 (i + 1) ⊆ Ico 1 N := fun j hj => by simp at hj ⊢; omega
  have hsub_high : Ico (i + 1) N ⊆ Ico 1 N := fun j hj => by simp at hj ⊢; omega
  have hpow01 : ∀ k : ℕ, 0 ≤ q ^ k ∧ q ^ k ≤ 1 := fun k =>
    ⟨pow_nonneg hq0.le k, pow_le_one₀ hq0.le hq1.le⟩
  obtain ⟨hP0, hP2⟩ := sum_mul_w_bounds hsub_low hq0.le hq1.le (g := fun j => q ^ (i - j))
    (fun j _ => (hpow01 _).1) (fun j _ => (hpow01 _).2)
  obtain ⟨hW10, hW12⟩ := sum_mul_w_bounds hsub_low hq0.le hq1.le (g := fun _ => 1)
    (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
  obtain ⟨hV0, hV2⟩ := sum_mul_w_bounds hsub_low hq0.le hq1.le (g := fun j => q ^ j)
    (fun j _ => (hpow01 _).1) (fun j _ => (hpow01 _).2)
  obtain ⟨hU0, hU2⟩ := sum_mul_w_bounds hsub_high hq0.le hq1.le (g := fun j => q ^ (j - i))
    (fun j _ => (hpow01 _).1) (fun j _ => (hpow01 _).2)
  obtain ⟨hW20, hW22⟩ := sum_mul_w_bounds hsub_high hq0.le hq1.le (g := fun _ => 1)
    (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
  obtain ⟨hQ0, hQ2⟩ := sum_mul_w_bounds hsub_high hq0.le hq1.le (g := fun j => q ^ (N - j))
    (fun j _ => (hpow01 _).1) (fun j _ => (hpow01 _).2)
  simp only [one_mul] at hW10 hW12 hW20 hW22
  have hqiq : q ^ i ≤ q := by
    calc q ^ i ≤ q ^ 1 := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
      _ = q := pow_one q
  have hqNiq : q ^ (N - i) ≤ q := by
    calc q ^ (N - i) ≤ q ^ 1 := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
      _ = q := pow_one q
  have hqNq : q ^ N ≤ q := by
    calc q ^ N ≤ q ^ 1 := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
      _ = q := pow_one q
  have e2 := sum_expand2 q i (fun j => 1 / ((N : ℝ) - j) + q / j)
  have e4 := sum_expand4 q i N (fun j => 1 / ((N : ℝ) - j) + q / j)
  rw [e2, e4]
  have hD := abs_TA_sub_le hq0.le hq1 hN0.le (pow_nonneg hq0.le i) hqi hqiq
    (pow_nonneg hq0.le _) hqNi (pow_le_one₀ hq0.le hq1.le) (pow_nonneg hq0.le _) hqN hqNq
    hP0 hP2 hW10 hW12 hW20 hW22 hQ0 hQ2 hU0 hU2 hV0 hV2
  refine (abs_sub_le _ _ _).trans ((add_le_add hD hmain).trans ?_)
  have hNR : ((m * b : ℕ) : ℝ) = m * b := by push_cast; ring
  rw [hNR]
  exact fixed_final_ineq h1q hm' (by positivity) (by positivity) hK0

-- Asymptotics of `t_{N x}` for `r > 1`, `x = a / b`, `N = m b`: the same expansion as `t^N`.
theorem isBigO_meanAbsorptionTime_fixed {r : ℝ} (hr : 1 < r) {a b : ℕ} (ha : 0 < a)
    (hab : a < b) :
    (fun m : ℕ => meanAbsorptionTime (m * b) (zero_lt_one.trans hr) (m * a) -
      (r / (r - 1) * ((m * b : ℕ) : ℝ) * log ((m * b : ℕ) : ℝ) +
        r / (r - 1) * ((m * b : ℕ) : ℝ) * (eulerMascheroniConstant + log (1 - 1 / r) +
          log (1 - (a : ℝ) / b) - 1 / r * log ((a : ℝ) / b)) +
        (r + 1) / (2 * (r - 1) ^ 2) * (r / (1 - (a : ℝ) / b) + 1 / ((a : ℝ) / b) - 1)))
      =O[atTop] (fun m : ℕ => (m : ℝ)⁻¹) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hq0 : 0 < r⁻¹ := inv_pos.2 hr0
  have hq1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  have hρ0 : 0 ≤ r⁻¹ ^ min a (b - a) := by positivity
  have hρ1 : r⁻¹ ^ min a (b - a) < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  have hK0 := Real.sqGeomSum_nonneg hq0.le
  refine Real.isBigO_inv_of_abs_le hρ0 hρ1 2 (7 * b * (2 * Real.sqGeomSum r⁻¹ + 1) / (1 - r⁻¹))
    (14 * (b : ℝ) ^ 2 / (1 - r⁻¹) ^ 3 + 7 * b / (1 - r⁻¹) ^ 2) ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  obtain ⟨hi0, hiN, -, -, hN0, -⟩ := fixed_setup ha hab hm
  obtain ⟨hqi, hqNi, hqN⟩ := pow_le_rho hq0.le hq1.le (m := m) hab
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1q : 0 < 1 - r⁻¹ := by linarith
  have hmain := abs_mainA_sub_le hr ha hab hm
  rw [meanAbsorptionTime_eq hr0 hr.ne' hi0 hiN]
  set q := r⁻¹ with hq
  set ρm := (q ^ min a (b - a)) ^ m with hρm
  set N := m * b with hN
  set i := m * a with hi
  have hsub_low : Ico 1 (i + 1) ⊆ Ico 1 N := fun j hj => by simp at hj ⊢; omega
  have hsub_high : Ico (i + 1) N ⊆ Ico 1 N := fun j hj => by simp at hj ⊢; omega
  have hpow01 : ∀ k : ℕ, 0 ≤ q ^ k ∧ q ^ k ≤ 1 := fun k =>
    ⟨pow_nonneg hq0.le k, pow_le_one₀ hq0.le hq1.le⟩
  obtain ⟨hP0, hP2⟩ := sum_mul_w_bounds hsub_low hq0.le hq1.le (g := fun j => q ^ (i - j))
    (fun j _ => (hpow01 _).1) (fun j _ => (hpow01 _).2)
  obtain ⟨hW10, hW12⟩ := sum_mul_w_bounds hsub_low hq0.le hq1.le (g := fun _ => 1)
    (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
  obtain ⟨hV0, hV2⟩ := sum_mul_w_bounds hsub_low hq0.le hq1.le (g := fun j => q ^ j)
    (fun j _ => (hpow01 _).1) (fun j _ => (hpow01 _).2)
  obtain ⟨hU0, hU2⟩ := sum_mul_w_bounds hsub_high hq0.le hq1.le (g := fun j => q ^ (j - i))
    (fun j _ => (hpow01 _).1) (fun j _ => (hpow01 _).2)
  obtain ⟨hW20, hW22⟩ := sum_mul_w_bounds hsub_high hq0.le hq1.le (g := fun _ => 1)
    (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
  obtain ⟨hQ0, hQ2⟩ := sum_mul_w_bounds hsub_high hq0.le hq1.le (g := fun j => q ^ (N - j))
    (fun j _ => (hpow01 _).1) (fun j _ => (hpow01 _).2)
  simp only [one_mul] at hW10 hW12 hW20 hW22
  have hqiq : q ^ i ≤ q := by
    calc q ^ i ≤ q ^ 1 := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
      _ = q := pow_one q
  have hqNiq : q ^ (N - i) ≤ q := by
    calc q ^ (N - i) ≤ q ^ 1 := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
      _ = q := pow_one q
  have hqNq : q ^ N ≤ q := by
    calc q ^ N ≤ q ^ 1 := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
      _ = q := pow_one q
  have e1 := sum_expand1 q i (fun j => 1 / ((N : ℝ) - j) + q / j)
  have e3 := sum_expand3 q i N (fun j => 1 / ((N : ℝ) - j) + q / j)
  rw [e1, e3]
  have hD := abs_T_sub_le hq1 hN0.le (pow_nonneg hq0.le i) hqi (pow_nonneg hq0.le _) hqNi
    (pow_le_one₀ hq0.le hq1.le) (pow_nonneg hq0.le _) hqN hqNq
    hP0 hP2 hW10 hW12 hW20 hW22 hQ0 hQ2
  have hD' : 6 * (N : ℝ) ^ 2 * ρm / (1 - q) ^ 2 ≤ 14 * (N : ℝ) ^ 2 * ρm / (1 - q) ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (0 : ℝ) ≤ (N : ℝ) ^ 2 * ρm := by positivity
    have h3 : (1 - q) ^ 3 ≤ (1 - q) ^ 2 := pow_le_pow_of_le_one h1q.le (by linarith) (by omega)
    nlinarith [mul_le_mul_of_nonneg_left h3 this]
  refine (abs_sub_le _ _ _).trans ((add_le_add (hD.trans hD') hmain).trans ?_)
  have hNR : ((m * b : ℕ) : ℝ) = m * b := by push_cast; ring
  rw [hNR]
  exact fixed_final_ineq h1q hm' (by positivity) (by positivity) hK0

-- Asymptotics of `t^0_{N x}` for `r > 1`, `x = a / b`, `N = m b`.
theorem isBigO_meanFixationTimeB_fixed {r : ℝ} (hr : 1 < r) {a b : ℕ} (ha : 0 < a)
    (hab : a < b) :
    (fun m : ℕ => meanFixationTimeB (m * b) (zero_lt_one.trans hr) (m * a) -
      (1 / (r - 1) * ((m * b : ℕ) : ℝ) * log ((m * b : ℕ) : ℝ) +
        1 / (r - 1) * ((m * b : ℕ) : ℝ) * (eulerMascheroniConstant + log (1 - 1 / r) -
          r * log (1 - (a : ℝ) / b) + log ((a : ℝ) / b)) +
        r * (r + 1) / (2 * (r - 1) ^ 2) * (1 / (1 - (a : ℝ) / b) + 1 / (r * ((a : ℝ) / b)) - 1)))
      =O[atTop] (fun m : ℕ => (m : ℝ)⁻¹) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hq0 : 0 < r⁻¹ := inv_pos.2 hr0
  have hq1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  have hρ0 : 0 ≤ r⁻¹ ^ min a (b - a) := by positivity
  have hρ1 : r⁻¹ ^ min a (b - a) < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  have hK0 := Real.sqGeomSum_nonneg hq0.le
  refine Real.isBigO_inv_of_abs_le hρ0 hρ1 2 (7 * b * (2 * Real.sqGeomSum r⁻¹ + 1) / (1 - r⁻¹))
    (14 * (b : ℝ) ^ 2 / (1 - r⁻¹) ^ 3 + 7 * b / (1 - r⁻¹) ^ 2) ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  obtain ⟨hi0, hiN, -, -, hN0, -⟩ := fixed_setup ha hab hm
  obtain ⟨hqi, hqNi, hqN⟩ := pow_le_rho hq0.le hq1.le (m := m) hab
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1q : 0 < 1 - r⁻¹ := by linarith
  have hmain := abs_mainB_sub_le hr ha hab hm
  rw [meanFixationTimeB_eq hr0 hr.ne' hi0 hiN]
  set q := r⁻¹ with hq
  set ρm := (q ^ min a (b - a)) ^ m with hρm
  set N := m * b with hN
  set i := m * a with hi
  have hsub_low : Ico 1 (i + 1) ⊆ Ico 1 N := fun j hj => by simp at hj ⊢; omega
  have hsub_high : Ico (i + 1) N ⊆ Ico 1 N := fun j hj => by simp at hj ⊢; omega
  have hpow01 : ∀ k : ℕ, 0 ≤ q ^ k ∧ q ^ k ≤ 1 := fun k =>
    ⟨pow_nonneg hq0.le k, pow_le_one₀ hq0.le hq1.le⟩
  obtain ⟨hP0, hP2⟩ := sum_mul_w_bounds hsub_low hq0.le hq1.le (g := fun j => q ^ (i - j))
    (fun j _ => (hpow01 _).1) (fun j _ => (hpow01 _).2)
  obtain ⟨hW10, hW12⟩ := sum_mul_w_bounds hsub_low hq0.le hq1.le (g := fun _ => 1)
    (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
  obtain ⟨hV0, hV2⟩ := sum_mul_w_bounds hsub_low hq0.le hq1.le (g := fun j => q ^ j)
    (fun j _ => (hpow01 _).1) (fun j _ => (hpow01 _).2)
  obtain ⟨hU0, hU2⟩ := sum_mul_w_bounds hsub_high hq0.le hq1.le (g := fun j => q ^ (j - i))
    (fun j _ => (hpow01 _).1) (fun j _ => (hpow01 _).2)
  obtain ⟨hW20, hW22⟩ := sum_mul_w_bounds hsub_high hq0.le hq1.le (g := fun _ => 1)
    (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
  obtain ⟨hQ0, hQ2⟩ := sum_mul_w_bounds hsub_high hq0.le hq1.le (g := fun j => q ^ (N - j))
    (fun j _ => (hpow01 _).1) (fun j _ => (hpow01 _).2)
  simp only [one_mul] at hW10 hW12 hW20 hW22
  have hqiq : q ^ i ≤ q := by
    calc q ^ i ≤ q ^ 1 := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
      _ = q := pow_one q
  have hqNiq : q ^ (N - i) ≤ q := by
    calc q ^ (N - i) ≤ q ^ 1 := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
      _ = q := pow_one q
  have hqNq : q ^ N ≤ q := by
    calc q ^ N ≤ q ^ 1 := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
      _ = q := pow_one q
  have e5 := sum_expand5 q hiN.le (fun j => 1 / ((N : ℝ) - j) + q / j)
  have e6 := sum_expand6 q hiN.le (fun j => 1 / ((N : ℝ) - j) + q / j)
  rw [e5, e6]
  have hD := abs_TB_sub_le hq0.le hq1 hN0.le (pow_nonneg hq0.le i) hqi
    (pow_le_one₀ hq0.le hq1.le) (pow_nonneg hq0.le _) hqNi hqNiq (pow_nonneg hq0.le _) hqN hqNq
    hP0 hP2 hW10 hW12 hW20 hW22 hQ0 hQ2 hU0 hU2 hV0 hV2
  refine (abs_sub_le _ _ _).trans ((add_le_add hD hmain).trans ?_)
  have hNR : ((m * b : ℕ) : ℝ) = m * b := by push_cast; ring
  rw [hNR]
  exact fixed_final_ineq h1q hm' (by positivity) (by positivity) hK0

/-! ### The main theorem -/

-- `t_fix` for `r > 1`, in terms of `r`.
theorem isBigO_meanFixationTimeA_one_of_one_lt {r : ℝ} (hr : 1 < r) :
    (fun N : ℕ => meanFixationTimeA N (zero_lt_one.trans hr) 1 -
      ((N : ℝ) * ((r + 1) / (r - 1)) * (log N + eulerMascheroniConstant + log (1 - r⁻¹)) -
        ((r + 1) / (r - 1)) ^ 2 / 2)) =O[atTop] (fun N : ℕ => (N : ℝ)⁻¹) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hq0 : 0 < r⁻¹ := inv_pos.2 hr0
  have hq1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  have h1 : r - 1 ≠ 0 := by linarith
  have h2 : (1 : ℝ) - r⁻¹ ≠ 0 := by linarith
  have hc : (1 + r⁻¹) / (1 - r⁻¹) = (r + 1) / (r - 1) := by
    rw [div_eq_div_iff h2 h1]; field_simp
  have hc2 : (1 + r⁻¹) ^ 2 / (2 * (1 - r⁻¹) ^ 2) = ((r + 1) / (r - 1)) ^ 2 / 2 := by
    rw [← hc, div_pow, div_div, mul_comm ((1 - r⁻¹) ^ 2)]
  refine (isBigO_tfix hq0 hq1).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 2] with N hN
  rw [meanFixationTimeA_one_eq hr0 hr.ne' hN, hc2, hc]

-- `t_1` for `r > 1`, in terms of `r`.
theorem isBigO_meanAbsorptionTime_one_of_one_lt {r : ℝ} (hr : 1 < r) :
    (fun N : ℕ => meanAbsorptionTime N (zero_lt_one.trans hr) 1 -
      ((r + 1) / r * N * log N + ((r + 1) / r * eulerMascheroniConstant + log (1 - r⁻¹)) * N -
        (1 + r ^ 2) / (2 * r * (r - 1)))) =O[atTop] (fun N : ℕ => (N : ℝ)⁻¹) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hq0 : 0 < r⁻¹ := inv_pos.2 hr0
  have hq1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  have h1 : r - 1 ≠ 0 := by linarith
  have h2 : (1 : ℝ) - r⁻¹ ≠ 0 := by linarith
  have hc : 1 + r⁻¹ = (r + 1) / r := by field_simp
  have hc2 : (1 + r⁻¹ ^ 2) / (2 * (1 - r⁻¹)) = (1 + r ^ 2) / (2 * r * (r - 1)) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    field_simp
    ring
  refine (isBigO_t1_of_lt_one hq0 hq1).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 2] with N hN
  rw [meanAbsorptionTime_one_eq hr0 hr.ne' hN, hc2, hc]

/-- **Asymptotics of mean fixation times in the Moran process with constant fitness**
(Pires–Neves). In the Moran process with `N` individuals, type A of fitness `r > 0` and type B of
fitness `1`, let `t_i` be the mean absorption time from `i` individuals of type A, `t^N_i` and
`t^0_i` the mean absorption times conditioned on fixation of A, respectively of B, and `γ` the
Euler–Mascheroni constant. Then:

* for `N ≥ 2`, `t^N_1 = t^0_{N-1}`: the mean conditional fixation time `t_fix` of a single mutant
  is the same for both types;
* if `r ≠ 1`, `t_fix = N (r + 1) / |r - 1| (log N + γ + log (1 - min (r, 1 / r)))
  - ((r + 1) / (r - 1))² / 2 + O(1 / N)` as `N → ∞`;
* if `r > 1`, `t_1 = (r + 1) / r · N log N + ((r + 1) / r · γ + log (1 - 1 / r)) N
  - (1 + r²) / (2 r (r - 1)) + O(1 / N)` as `N → ∞`;
* if `r < 1`, `t_1 = -log (1 - r) / r · N + r / (1 - r) + O(1 / N)` as `N → ∞`;
* if `r > 1`, for naturals `0 < a < b`, `x = a / b` and `N = m b` (so that `N x = m a`), as
  `m → ∞`,
  `t^N_{N x} = r / (r - 1) · N log N + r / (r - 1) · N (γ + log (1 - 1 / r) + log (1 - x)
  - log x / r) + (r + 1) / (2 (r - 1)²) (r / (1 - x) + 1 / x - 1) + O(1 / m)`,
  `t^0_{N x} = 1 / (r - 1) · N log N + 1 / (r - 1) · N (γ + log (1 - 1 / r) - r log (1 - x)
  + log x) + r (r + 1) / (2 (r - 1)²) (1 / (1 - x) + 1 / (r x) - 1) + O(1 / m)`,
  and `t_{N x}` has the same expansion as `t^N_{N x}`;
* for `0 ≤ i ≤ N`, `t^N_i`, `t^0_i` and `t_i` for fitness `r` equal `t^0_{N-i}`, `t^N_{N-i}` and
  `t_{N-i}` for fitness `1 / r` (exchanging the roles of the types);
* if `r = 1`, for naturals `0 < a < b`, `x = a / b` and `N = m b`,
  `t^N_{N x} = -(1 - x) log (1 - x) / x · N² - N / 2 + O(1)` as `m → ∞`.

The constant terms of `t_fix` and of `t_1` for `r > 1` are negative; Theorems 1 and 2 of
arXiv:2212.14748v2 print them with a plus sign. -/
theorem moran_meanFixationTime_asymptotics {r : ℝ} (hr : 0 < r) :
    (∀ N : ℕ, 2 ≤ N → meanFixationTimeA N hr 1 = meanFixationTimeB N hr (N - 1)) ∧
    (r ≠ 1 → (fun N : ℕ => meanFixationTimeA N hr 1 -
        ((N : ℝ) * ((r + 1) / |r - 1|) *
            (log N + eulerMascheroniConstant + log (1 - min r r⁻¹)) -
          ((r + 1) / (r - 1)) ^ 2 / 2)) =O[atTop] (fun N : ℕ => (N : ℝ)⁻¹)) ∧
    (1 < r → (fun N : ℕ => meanAbsorptionTime N hr 1 -
        ((r + 1) / r * N * log N + ((r + 1) / r * eulerMascheroniConstant + log (1 - r⁻¹)) * N -
          (1 + r ^ 2) / (2 * r * (r - 1)))) =O[atTop] (fun N : ℕ => (N : ℝ)⁻¹)) ∧
    (r < 1 → (fun N : ℕ => meanAbsorptionTime N hr 1 -
        (-log (1 - r) / r * N + r / (1 - r))) =O[atTop] (fun N : ℕ => (N : ℝ)⁻¹)) ∧
    (1 < r → ∀ a b : ℕ, 0 < a → a < b →
      (fun m : ℕ => meanFixationTimeA (m * b) hr (m * a) -
          (r / (r - 1) * ((m * b : ℕ) : ℝ) * log ((m * b : ℕ) : ℝ) +
            r / (r - 1) * ((m * b : ℕ) : ℝ) * (eulerMascheroniConstant + log (1 - 1 / r) +
              log (1 - (a : ℝ) / b) - 1 / r * log ((a : ℝ) / b)) +
            (r + 1) / (2 * (r - 1) ^ 2) * (r / (1 - (a : ℝ) / b) + 1 / ((a : ℝ) / b) - 1)))
          =O[atTop] (fun m : ℕ => (m : ℝ)⁻¹) ∧
      (fun m : ℕ => meanFixationTimeB (m * b) hr (m * a) -
          (1 / (r - 1) * ((m * b : ℕ) : ℝ) * log ((m * b : ℕ) : ℝ) +
            1 / (r - 1) * ((m * b : ℕ) : ℝ) * (eulerMascheroniConstant + log (1 - 1 / r) -
              r * log (1 - (a : ℝ) / b) + log ((a : ℝ) / b)) +
            r * (r + 1) / (2 * (r - 1) ^ 2) *
              (1 / (1 - (a : ℝ) / b) + 1 / (r * ((a : ℝ) / b)) - 1)))
          =O[atTop] (fun m : ℕ => (m : ℝ)⁻¹) ∧
      (fun m : ℕ => meanAbsorptionTime (m * b) hr (m * a) -
          (r / (r - 1) * ((m * b : ℕ) : ℝ) * log ((m * b : ℕ) : ℝ) +
            r / (r - 1) * ((m * b : ℕ) : ℝ) * (eulerMascheroniConstant + log (1 - 1 / r) +
              log (1 - (a : ℝ) / b) - 1 / r * log ((a : ℝ) / b)) +
            (r + 1) / (2 * (r - 1) ^ 2) * (r / (1 - (a : ℝ) / b) + 1 / ((a : ℝ) / b) - 1)))
          =O[atTop] (fun m : ℕ => (m : ℝ)⁻¹)) ∧
    (∀ N i : ℕ, i ≤ N →
      meanFixationTimeA N hr i = meanFixationTimeB N (inv_pos.2 hr) (N - i) ∧
      meanFixationTimeB N hr i = meanFixationTimeA N (inv_pos.2 hr) (N - i) ∧
      meanAbsorptionTime N hr i = meanAbsorptionTime N (inv_pos.2 hr) (N - i)) ∧
    (r = 1 → ∀ a b : ℕ, 0 < a → a < b →
      (fun m : ℕ => meanFixationTimeA (m * b) hr (m * a) -
        (-((1 - (a : ℝ) / b) * log (1 - (a : ℝ) / b) / ((a : ℝ) / b)) * ((m * b : ℕ) : ℝ) ^ 2 -
          ((m * b : ℕ) : ℝ) / 2)) =O[atTop] (fun _ : ℕ => (1 : ℝ))) := by
  refine ⟨fun N hN => meanFixationTimeA_one_eq_meanFixationTimeB hr hN, fun hr1 => ?_,
    fun h => isBigO_meanAbsorptionTime_one_of_one_lt h, fun h => ?_,
    fun h a b ha hab => ⟨isBigO_meanFixationTimeA_fixed h ha hab,
      isBigO_meanFixationTimeB_fixed h ha hab, isBigO_meanAbsorptionTime_fixed h ha hab⟩,
    fun N i hi => ⟨meanFixationTimeA_eq_meanFixationTimeB_rev hr hi,
      meanFixationTimeB_eq_meanFixationTimeA_rev hr hi, meanAbsorptionTime_eq_rev hr hi⟩,
    fun h a b ha hab => ?_⟩
  · -- `t_fix`, by the case `r > 1` and the symmetry `r ↔ 1 / r`
    rcases lt_or_gt_of_ne hr1 with h | h
    · have hi : 1 < r⁻¹ := (one_lt_inv₀ hr).2 h
      have h1 : r - 1 ≠ 0 := by linarith
      have h2 : r⁻¹ - 1 ≠ 0 := by linarith
      have hc : (r⁻¹ + 1) / (r⁻¹ - 1) = (r + 1) / |r - 1| := by
        rw [abs_of_neg (by linarith), div_eq_div_iff h2 (by linarith)]
        field_simp
        ring
      have hc2 : ((r⁻¹ + 1) / (r⁻¹ - 1)) ^ 2 = ((r + 1) / (r - 1)) ^ 2 := by
        rw [hc, abs_of_neg (by linarith), div_neg, neg_sq]
      have hmin : min r r⁻¹ = r := min_eq_left (le_of_lt (h.trans hi))
      refine (isBigO_meanFixationTimeA_one_of_one_lt hi).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_ge_atTop 2] with N hN
      rw [← meanFixationTimeA_one_inv hr hN, hc2, hc, inv_inv, hmin]
    · have hmin : min r r⁻¹ = r⁻¹ :=
        min_eq_right ((inv_lt_one_of_one_lt₀ h).le.trans h.le)
      refine (isBigO_meanFixationTimeA_one_of_one_lt h).congr' ?_ EventuallyEq.rfl
      filter_upwards with N
      rw [abs_of_pos (by linarith), hmin]
  · -- `t_1` for `r < 1`
    refine (isBigO_t1_of_lt_one' hr h).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 2] with N hN
    rw [meanAbsorptionTime_one_eq' hr h.ne hN]
  · -- the neutral process
    subst h
    exact isBigO_neutral ha hab

end Domains.Biology.PopulationGenetics.MoranFixationTimes
