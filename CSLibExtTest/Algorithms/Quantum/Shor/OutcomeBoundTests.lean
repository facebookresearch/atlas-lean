/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Quantum.Shor.OutcomeBound
public import MathlibExt.QuantumInformation.Finite.QuantumFourierTransformDFT
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum

/-!
# Tests for the outcome probabilities of Shor's period-finding state

Definition-level tests compute `periodState`, `transformedState`, `outcomeProb` and `reducedAmp`
from their definitions at small sizes; statement tests instantiate each theorem with explicit
hypotheses; necessity tests show that `k < q` and the exact period (reduction), `r ∣ q` (exact
values), the threshold and `2 * |t| ≤ r` (lower bound) cannot simply be dropped.
The numbers `N = 15`, `x = 7`, `r = 4`, `q = 256` and `N = 21`, `x = 2`, `r = 6`,
`q = 512` are the two boundary instances of the order-finding analysis.
-/

@[expose] public section

open Cslib.Shor MathlibExt.QuantumInformation.Finite.QuantumFourierTransform

namespace CslibTest.Shor.OutcomeBoundTests

/-- The register `a ↦ a mod m` repeats exactly with period `m`. -/
private theorem natCast_period (m : ℕ) (a b : ℕ) :
    ((a : ZMod m) = (b : ZMod m)) ↔ a ≡ b [MOD m] :=
  ZMod.natCast_eq_natCast_iff a b m

private theorem sqrt_four : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
  have h : ((4 : ℕ) : ℝ) = 2 ^ 2 := by norm_num
  rw [h]
  exact Real.sqrt_sq (by norm_num)

/-- `periodState` puts `q ^ (-1/2) = 1/2` on `(a, f a)` and `0` elsewhere (`q = 4`). -/
theorem shorOutcome_periodState_apply :
    periodState 4 (fun a => Fin.ofNat 4 a) (1, 1) = 1 / 2 ∧
      periodState 4 (fun a => Fin.ofNat 4 a) (1, 0) = 0 := by
  have h1 : Fin.ofNat 4 ((1 : Fin 4) : ℕ) = (1 : Fin 4) := by decide
  have h0 : Fin.ofNat 4 ((1 : Fin 4) : ℕ) ≠ (0 : Fin 4) := by decide
  have hsqrt : (((Real.sqrt ((4 : ℕ) : ℝ)) : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [sqrt_four]
    simp
  constructor
  · simp only [periodState]
    rw [ite_eq_left h1, hsqrt]
  · simp only [periodState]
    rw [ite_eq_right h0]

/-- From the definitions: after `A_4 ⊗ 1`, the state with second register `a mod 4` has entry
`i / 4` at `(1, 1)`, the phase `exp (2 π i / 4) = i` of `A_4` times `1/2` times `1/2`. -/
theorem shorOutcome_transformedState_four :
    transformedState 4 (fun a => Fin.ofNat 4 a) (1, 1) = Complex.I / 4 := by
  have hinj : ∀ a : Fin 4, Fin.ofNat 4 (a : ℕ) = (1 : Fin 4) → a = 1 := by decide
  have hA : qftMatrix 4 (1 : Fin 4) (1 : Fin 4) = Complex.I / 2 := by
    rw [qftMatrix_four]
    simp [Matrix.of_apply]
  have hper : periodState 4 (fun a => Fin.ofNat 4 a) (1, 1) = 1 / 2 :=
    shorOutcome_periodState_apply.1
  simp only [transformedState, Matrix.mulVec_apply_eq_sum]
  rw [Finset.sum_eq_single (1, 1)]
  · rw [Matrix.kronecker_apply, Matrix.one_apply_eq, hA, hper]
    ring
  · intro j _ hj
    obtain ⟨a, y⟩ := j
    rw [Matrix.kronecker_apply]
    by_cases hy : y = 1
    · have ha : a ≠ 1 := fun hcon => hj (Prod.ext_iff.mpr ⟨hcon, hy⟩)
      have hne : Fin.ofNat 4 (a : ℕ) ≠ y := by
        rw [hy]
        exact fun h => ha (hinj _ h)
      simp only [periodState]
      rw [ite_eq_right hne, mul_zero]
    · rw [Matrix.one_apply_ne (Ne.symm hy), mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ (1, 1)) h

/-- From the definitions: the outcome `(1, 1)` above has probability `1 / 16`. -/
theorem shorOutcome_outcomeProb_four :
    outcomeProb 4 (fun a => Fin.ofNat 4 a) 1 1 = 1 / 16 := by
  simp only [outcomeProb]
  rw [shorOutcome_transformedState_four]
  simp [Complex.norm_I]
  norm_num

/-- From the definition: with `q = 7`, `r = 4`, `k = 3` the reduced amplitude has the single
term `b = 0` (`⌊(7 - 3 - 1) / 4⌋ = 0`), so `reducedAmp 7 4 3 0 = 1 / 7`. -/
theorem shorOutcome_reducedAmp_single :
    reducedAmp 7 4 3 0 = 1 / 7 := by
  simp [reducedAmp]

/-- From the definition: `reducedAmp 4 2 0 1 = (1 + i) / 4`, the terms `b = 0, 1` with
`exp (2 π i / 4) = i`. -/
theorem shorOutcome_reducedAmp_phase :
    reducedAmp 4 2 0 1 = (1 + Complex.I) / 4 := by
  have harg : (2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) * ((1 : ℤ) : ℂ) / ((4 : ℕ) : ℂ)) =
      (Real.pi : ℂ) / 2 * Complex.I := by
    ring
  have hexp : Complex.exp (2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) * ((1 : ℤ) : ℂ) /
      ((4 : ℕ) : ℂ)) = Complex.I := by
    rw [harg, Complex.exp_pi_div_two_mul_I]
  have hexp0 : Complex.exp (2 * Real.pi * Complex.I * ((0 : ℕ) : ℂ) * ((1 : ℤ) : ℂ) /
      ((4 : ℕ) : ℂ)) = 1 := by
    simp
  simp only [reducedAmp, Finset.sum_range_succ, Finset.sum_range_zero]
  rw [hexp0, hexp]
  ring

/-- `transformedState_apply` at `q = 2` with a constant register: the entry at `(1, 0)` is
`(1 + exp (π i)) / 2 = 0`. -/
theorem shorOutcome_transformedState_apply_const :
    transformedState 2 (fun _ => (0 : Fin 1)) (1, 0) = 0 := by
  have hfilter : (Finset.range 2).filter (fun a => (fun _ => (0 : Fin 1)) a = (0 : Fin 1)) =
      Finset.range 2 :=
    Finset.filter_true_of_mem (fun _ _ => rfl)
  have hc : ((1 : Fin 2) : ℕ) = 1 := by decide
  have harg : (2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) * ((1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) =
      Real.pi * Complex.I := by
    ring
  have hf1 : Complex.exp (2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) * ((1 : ℕ) : ℂ) /
      ((2 : ℕ) : ℂ)) = -1 := by
    rw [harg, Complex.exp_pi_mul_I]
  have hf0 : Complex.exp (2 * Real.pi * Complex.I * ((0 : ℕ) : ℂ) * ((1 : ℕ) : ℂ) /
      ((2 : ℕ) : ℂ)) = 1 := by
    simp
  rw [transformedState_apply, hfilter, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, hc, hf0, hf1]
  simp

/-- `transformedState_apply` at `q = 4`, register `a mod 4`, outcome `(1, 1)` agrees with the
definition-level value `i / 4`: only `a = 1` is in the sum, with phase `exp (2 π i / 4)`. -/
theorem shorOutcome_transformedState_apply_four :
    (4 : ℂ)⁻¹ * ∑ a ∈ (Finset.range 4).filter (fun a => Fin.ofNat 4 a = 1),
      Complex.exp (2 * Real.pi * Complex.I * a * (((1 : Fin 4) : ℕ) : ℂ) / (4 : ℕ)) =
        Complex.I / 4 := by
  exact (transformedState_apply 4 (fun a => Fin.ofNat 4 a) 1 1).symm.trans
    shorOutcome_transformedState_four

/-- `outcomeProb_eq_reducedAmp` at `q = 7`, `r = 4`, `k = 3`, `c = 0`, `d = 0`: probability
`1 / 49`. -/
theorem shorOutcome_eq_reducedAmp_instance :
    outcomeProb 7 (fun a => (a : ZMod 4)) 0 ((3 : ℕ) : ZMod 4) = 1 / 49 := by
  have h : outcomeProb 7 (fun a => (a : ZMod 4)) 0 ((3 : ℕ) : ZMod 4) =
      ‖reducedAmp 7 4 3 0‖ ^ 2 :=
    outcomeProb_eq_reducedAmp (natCast_period 4) (by norm_num : 3 < 4) (by norm_num : 3 < 7)
      (0 : Fin 7) (0 : ℤ)
  rw [h, shorOutcome_reducedAmp_single]
  simp
  norm_num

/-- `outcomeProb_eq_reducedAmp` with `d ≠ 0`: at `q = 4`, `r = 2`, `k = 0`, `c = 1`, `d = 1` the
reduced phase is `t = r c - d q = -2`. -/
theorem shorOutcome_eq_reducedAmp_shift :
    outcomeProb 4 (fun a => (a : ZMod 2)) 1 ((0 : ℕ) : ZMod 2) = ‖reducedAmp 4 2 0 (-2)‖ ^ 2 := by
  exact outcomeProb_eq_reducedAmp (natCast_period 2) (by norm_num : 0 < 2) (by norm_num : 0 < 4)
    (1 : Fin 4) (1 : ℤ)

/-- `outcomeProb_of_dvd` at `q = 8`, `r = 2`: the outcome `(4, 1)` has probability `1 / 4` and
`(2, 0)` has probability `0`, since `q / r = 4` divides `4` but not `2`. -/
theorem shorOutcome_of_dvd_instance :
    outcomeProb 8 (fun a => (a : ZMod 2)) 4 ((1 : ℕ) : ZMod 2) = 1 / 4 ∧
      outcomeProb 8 (fun a => (a : ZMod 2)) 2 ((0 : ℕ) : ZMod 2) = 0 := by
  have h1 : outcomeProb 8 (fun a => (a : ZMod 2)) 4 ((1 : ℕ) : ZMod 2) =
      (if 8 / 2 ∣ ((4 : Fin 8) : ℕ) then 1 / (2 : ℝ) ^ 2 else 0) :=
    outcomeProb_of_dvd (natCast_period 2) (by decide : 2 ∣ 8) (by norm_num : 1 < 2) (4 : Fin 8)
  have h2 : outcomeProb 8 (fun a => (a : ZMod 2)) 2 ((0 : ℕ) : ZMod 2) =
      (if 8 / 2 ∣ ((2 : Fin 8) : ℕ) then 1 / (2 : ℝ) ^ 2 else 0) :=
    outcomeProb_of_dvd (natCast_period 2) (by decide : 2 ∣ 8) (by norm_num : 0 < 2) (2 : Fin 8)
  have hc1 : (8 / 2 ∣ ((4 : Fin 8) : ℕ)) := by decide
  have hc2 : ¬ (8 / 2 ∣ ((2 : Fin 8) : ℕ)) := by decide
  constructor
  · rw [h1, ite_eq_left hc1]
    norm_num
  · rw [h2, ite_eq_right hc2]

/-- `7` has order `4` modulo `15`. -/
private theorem orderOf_seven : orderOf (ZMod.unitOfCoprime 7 (by norm_num) : (ZMod 15)ˣ) = 4 := by
  have h4 : (ZMod.unitOfCoprime 7 (by norm_num) : (ZMod 15)ˣ) ^ 4 = 1 := by decide
  have h1 : (ZMod.unitOfCoprime 7 (by norm_num) : (ZMod 15)ˣ) ≠ 1 := by decide
  have h2 : (ZMod.unitOfCoprime 7 (by norm_num) : (ZMod 15)ˣ) ^ 2 ≠ 1 := by decide
  have hdvd : orderOf (ZMod.unitOfCoprime 7 (by norm_num) : (ZMod 15)ˣ) ∣ 4 :=
    orderOf_dvd_iff_pow_eq_one.mpr h4
  have hne1 : orderOf (ZMod.unitOfCoprime 7 (by norm_num) : (ZMod 15)ˣ) ≠ 1 :=
    fun h => h1 (orderOf_eq_one_iff.mp h)
  have hne2 : orderOf (ZMod.unitOfCoprime 7 (by norm_num) : (ZMod 15)ˣ) ≠ 2 := by
    intro h
    apply h2
    rw [← h]
    exact pow_orderOf_eq_one _
  have hmem : orderOf (ZMod.unitOfCoprime 7 (by norm_num) : (ZMod 15)ˣ) ∈ Nat.divisors 4 :=
    Nat.mem_divisors.mpr ⟨hdvd, by norm_num⟩
  have hdiv4 : Nat.divisors 4 = {1, 2, 4} := by decide
  rw [hdiv4] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h
  · exact absurd h hne1
  · exact absurd h hne2
  · exact h

/-- Shor's divisible boundary instance `N = 15`, `x = 7`, `r = 4`, `q = 256`: the outcome
`(64, 7 ^ 1)` has probability exactly `1 / 16`. -/
theorem shorOutcome_fifteen_seven :
    outcomeProb 256 (fun a => ((ZMod.unitOfCoprime 7 (by norm_num) : (ZMod 15)ˣ) : ZMod 15) ^ a)
      64 (((ZMod.unitOfCoprime 7 (by norm_num) : (ZMod 15)ˣ) : ZMod 15) ^ 1) = 1 / 16 := by
  have hfgen : ∀ x : (ZMod 15)ˣ, ∀ a b : ℕ, ((x : ZMod 15) ^ a = (x : ZMod 15) ^ b ↔
      a ≡ b [MOD orderOf x]) := by
    intro x a b
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.ext_iff]
    exact pow_eq_pow_iff_modEq
  have hf := hfgen (ZMod.unitOfCoprime 7 (by norm_num) : (ZMod 15)ˣ)
  have hord : orderOf (ZMod.unitOfCoprime 7 (by norm_num) : (ZMod 15)ˣ) = 4 := orderOf_seven
  have h := outcomeProb_of_dvd (q := 256) (k := 1) hf
    (by rw [hord]; decide) (by rw [hord]; norm_num) (64 : Fin 256)
  rw [hord] at h
  have hc : (256 / 4 ∣ ((64 : Fin 256) : ℕ)) := by decide
  rw [ite_eq_left hc] at h
  have h16 : (1 / ((4 : ℕ) : ℝ) ^ 2 : ℝ) = 1 / 16 := by norm_num
  rwa [h16] at h

/-- `exists_le_sq_mul_norm_reducedAmp_sq` applies to `r = 6`, `k = 0`, `t = 3` (`2 |t| = r`)
and `q = 6 M`. -/
theorem shorOutcome_asymptotic_instance :
    ∃ M : ℕ, 4 / Real.pi ^ 2 - 1 / 10 ≤ (6 : ℝ) ^ 2 * ‖reducedAmp (M * 6) 6 0 3‖ ^ 2 := by
  obtain ⟨M, hM⟩ := exists_le_sq_mul_norm_reducedAmp_sq (ε := 1 / 10) (by norm_num)
  refine ⟨M, ?_⟩
  have h := hM (M * 6) 6 0 3 le_rfl (by norm_num) (by norm_num)
  rwa [Nat.cast_ofNat] at h

/-- `2` has order `6` modulo `21`. -/
private theorem orderOf_two : orderOf (ZMod.unitOfCoprime 2 (by norm_num) : (ZMod 21)ˣ) = 6 := by
  have h6 : (ZMod.unitOfCoprime 2 (by norm_num) : (ZMod 21)ˣ) ^ 6 = 1 := by decide
  have h1 : (ZMod.unitOfCoprime 2 (by norm_num) : (ZMod 21)ˣ) ≠ 1 := by decide
  have h2 : (ZMod.unitOfCoprime 2 (by norm_num) : (ZMod 21)ˣ) ^ 2 ≠ 1 := by decide
  have h3 : (ZMod.unitOfCoprime 2 (by norm_num) : (ZMod 21)ˣ) ^ 3 ≠ 1 := by decide
  have hdvd : orderOf (ZMod.unitOfCoprime 2 (by norm_num) : (ZMod 21)ˣ) ∣ 6 :=
    orderOf_dvd_iff_pow_eq_one.mpr h6
  have hne1 : orderOf (ZMod.unitOfCoprime 2 (by norm_num) : (ZMod 21)ˣ) ≠ 1 :=
    fun h => h1 (orderOf_eq_one_iff.mp h)
  have hne2 : orderOf (ZMod.unitOfCoprime 2 (by norm_num) : (ZMod 21)ˣ) ≠ 2 := by
    intro h
    have hpow := pow_orderOf_eq_one (ZMod.unitOfCoprime 2 (by norm_num) : (ZMod 21)ˣ)
    rw [h] at hpow
    exact h2 hpow
  have hne3 : orderOf (ZMod.unitOfCoprime 2 (by norm_num) : (ZMod 21)ˣ) ≠ 3 := by
    intro h
    apply h3
    rw [← h]
    exact pow_orderOf_eq_one _
  have hmem : orderOf (ZMod.unitOfCoprime 2 (by norm_num) : (ZMod 21)ˣ) ∈ Nat.divisors 6 :=
    Nat.mem_divisors.mpr ⟨hdvd, by norm_num⟩
  have hdiv6 : Nat.divisors 6 = {1, 2, 3, 6} := by decide
  rw [hdiv6] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h
  · exact absurd h hne1
  · exact absurd h hne2
  · exact absurd h hne3
  · exact h

/-- The hypotheses of the order-finding bounds are jointly satisfiable at Shor's non-divisible
boundary instance `N = 21`, `x = 2`, `r = 6`, `q = 512`, `c = 85`, `d = 1`, `k = 0`:
`N ^ 2 = 441 ≤ 512`, `0 < 6` and `2 |6 · 85 - 512| = 4 ≤ 6`. -/
theorem shorOutcome_twentyone_two_hypotheses :
    (21 : ℕ) ^ 2 ≤ 512 ∧ 0 < orderOf (ZMod.unitOfCoprime 2 (by norm_num) : (ZMod 21)ˣ) ∧
      2 * |(orderOf (ZMod.unitOfCoprime 2 (by norm_num) : (ZMod 21)ˣ) : ℤ) * ((85 : Fin 512) : ℕ)
        - 1 * (512 : ℕ)| ≤ (orderOf (ZMod.unitOfCoprime 2 (by norm_num) : (ZMod 21)ˣ) : ℤ) := by
  have hord : orderOf (ZMod.unitOfCoprime 2 (by norm_num) : (ZMod 21)ˣ) = 6 := orderOf_two
  have h85 : ((85 : Fin 512) : ℕ) = 85 := by decide
  rw [hord, h85]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- `exists_one_div_three_mul_sq_le_outcomeProb` composes with an instance: for `N ≥ N₀` and the
outcome `(0, x ^ 0)` (`c = 0`, `d = 0`), the probability is at least `1 / (3 r ^ 2)`. -/
theorem shorOutcome_one_div_three_instance :
    ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ x : (ZMod N)ˣ,
      1 / (3 * (orderOf x : ℝ) ^ 2) ≤
        outcomeProb (N ^ 2) (fun a => (x : ZMod N) ^ a) ⟨0, pow_pos (NeZero.pos N) 2⟩
          ((x : ZMod N) ^ 0) := by
  obtain ⟨N₀, hN₀⟩ := exists_one_div_three_mul_sq_le_outcomeProb
  refine ⟨N₀, fun N _ hN x => ?_⟩
  have hval : ((((⟨0, pow_pos (NeZero.pos N) 2⟩ : Fin (N ^ 2))) : ℕ)) = 0 := rfl
  have hcond : (2:ℤ) * |(orderOf x : ℤ) * ((((⟨0, pow_pos (NeZero.pos N) 2⟩ :
      Fin (N ^ 2))) : ℕ)) - 0 * ((N ^ 2 : ℕ):ℤ)| ≤ (orderOf x : ℤ) := by
    rw [hval, Nat.cast_zero, mul_zero, zero_mul, sub_zero, abs_zero, mul_zero]
    exact Nat.cast_nonneg _
  exact hN₀ N hN x (N ^ 2) ⟨0, pow_pos (NeZero.pos N) 2⟩ 0 0 le_rfl (orderOf_pos x) hcond

/-- `k < q` is needed in `outcomeProb_eq_reducedAmp`: for `q = 1`, `r = 3`, `k = 2` no `a < 1`
has `a ≡ 2 (mod 3)`, so the outcome has probability `0`, while the truncated subtraction gives
`reducedAmp 1 3 2 0` one term and squared norm `1`. -/
theorem shorOutcome_hkq_needed :
    outcomeProb 1 (fun a => (a : ZMod 3)) 0 ((2 : ℕ) : ZMod 3) = 0 ∧
      ‖reducedAmp 1 3 2 0‖ ^ 2 = 1 := by
  have hfilter : (Finset.range 1).filter
      (fun a => (fun a => ((a:ℕ):ZMod 3)) a = ((2:ℕ):ZMod 3)) = ∅ := by decide
  have ht : transformedState 1 (fun a => (a:ZMod 3)) (0, ((2:ℕ):ZMod 3)) = 0 := by
    rw [transformedState_apply, hfilter, Finset.sum_empty, mul_zero]
  have hr : reducedAmp 1 3 2 0 = 1 := by
    simp [reducedAmp]
  constructor
  · simp only [outcomeProb]
    rw [ht, norm_zero]
    norm_num
  · rw [hr, norm_one, one_pow]

/-- An exact period is needed: the constant register has period `2` but not exact period `2`;
its outcome `(0, 0)` at `q = 2` has probability `1`, not `‖reducedAmp 2 2 0 0‖ ^ 2 = 1 / 4`. -/
theorem shorOutcome_hf_needed :
    outcomeProb 2 (fun _ => (0 : Fin 1)) 0 0 = 1 ∧ ‖reducedAmp 2 2 0 0‖ ^ 2 = 1 / 4 := by
  have hfilter : (Finset.range 2).filter (fun a => (fun _ => (0 : Fin 1)) a = (0 : Fin 1)) =
      Finset.range 2 :=
    Finset.filter_true_of_mem (fun _ _ => rfl)
  have hc : ((0 : Fin 2) : ℕ) = 0 := by decide
  have hf0 : Complex.exp (2 * Real.pi * Complex.I * ((0:ℕ):ℂ) * ((0:ℕ):ℂ) / ((2:ℕ):ℂ)) = 1 := by
    simp
  have hf1 : Complex.exp (2 * Real.pi * Complex.I * ((1:ℕ):ℂ) * ((0:ℕ):ℂ) / ((2:ℕ):ℂ)) = 1 := by
    simp
  have ht : transformedState 2 (fun _ => (0 : Fin 1)) (0, 0) = 1 := by
    rw [transformedState_apply, hfilter, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, hc, hf0, hf1, (Nat.cast_ofNat : ((2:ℕ):ℂ) = 2),
      (by norm_num : ((0:ℂ) + 1) + 1 = 2), inv_mul_cancel₀ (by norm_num : (2:ℂ) ≠ 0)]
  have hr : reducedAmp 2 2 0 0 = (2:ℂ)⁻¹ := by
    simp [reducedAmp]
  constructor
  · simp only [outcomeProb]
    rw [ht, norm_one, one_pow]
  · rw [hr]
    simp
    norm_num

/-- `r ∣ q` is needed in `outcomeProb_of_dvd`: for `q = 3`, `r = 2` the outcome `(0, 0)` has
probability `4 / 9`, not `1 / r ^ 2 = 1 / 4`. -/
theorem shorOutcome_hrq_needed :
    outcomeProb 3 (fun a => (a : ZMod 2)) 0 ((0 : ℕ) : ZMod 2) = 4 / 9 := by
  have hfilter : (Finset.range 3).filter
      (fun a => (fun a => ((a:ℕ):ZMod 2)) a = ((0:ℕ):ZMod 2)) = {0, 2} := by decide
  have hc : ((0 : Fin 3) : ℕ) = 0 := by decide
  have hf0 : Complex.exp (2 * Real.pi * Complex.I * ((0:ℕ):ℂ) * ((0:ℕ):ℂ) / ((3:ℕ):ℂ)) = 1 := by
    simp
  have hf2 : Complex.exp (2 * Real.pi * Complex.I * ((2:ℕ):ℂ) * ((0:ℕ):ℂ) / ((3:ℕ):ℂ)) = 1 := by
    simp
  have ht : transformedState 3 (fun a => (a:ZMod 2)) (0, ((0:ℕ):ZMod 2)) = 2 / 3 := by
    rw [transformedState_apply, hfilter, Finset.sum_pair (by norm_num : (0:ℕ) ≠ 2), hc, hf0, hf2,
      (Nat.cast_ofNat : ((3:ℕ):ℂ) = 3), (by norm_num : ((1:ℂ) + 1) = 2)]
    ring
  simp only [outcomeProb]
  rw [ht]
  simp
  norm_num

/-- A threshold is needed: at `q = 7`, `r = 4`, `k = 3`, `t = 0` (so `1 · r ≤ q`) the bound
`4 / π ^ 2 - 1 / 20` fails, as `r ^ 2 ‖reducedAmp 7 4 3 0‖ ^ 2 = 16 / 49`; so no `M ≤ 1` works for
`ε = 1 / 20`, and `16 / 49 < 1 / 3`. -/
theorem shorOutcome_threshold_needed :
    (4 : ℝ) ^ 2 * ‖reducedAmp 7 4 3 0‖ ^ 2 = 16 / 49 ∧ (16 / 49 : ℝ) < 4 / Real.pi ^ 2 - 1 / 20 ∧
      (16 / 49 : ℝ) < 1 / 3 := by
  have h7 : reducedAmp 7 4 3 0 = 1 / 7 := shorOutcome_reducedAmp_single
  have hn : ‖(1 / 7 : ℂ)‖ ^ 2 = 1 / 49 := by
    simp
    norm_num
  have hpi2 : Real.pi ^ 2 < 3.15 ^ 2 := by
    rw [sq_lt_sq, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0:ℝ) < 3.15)]
    exact Real.pi_lt_d2
  have key : (369:ℝ) * Real.pi ^ 2 < 3920 := by
    calc (369:ℝ) * Real.pi ^ 2 < 369 * 3.15 ^ 2 :=
          mul_lt_mul_of_pos_left hpi2 (by norm_num)
      _ < 3920 := by norm_num
  refine ⟨?_, ?_, by norm_num⟩
  · rw [h7, hn]
    norm_num
  · have hpos2 : (0:ℝ) < Real.pi ^ 2 := pow_pos Real.pi_pos 2
    have e : (16/49 + 1/20 : ℝ) = 369/980 := by norm_num
    have e2 : (369/980 : ℝ) * Real.pi ^ 2 = 369 * Real.pi ^ 2 / 980 := by ring
    rw [lt_sub_iff_add_lt, e, lt_div_iff₀ hpos2, e2, div_lt_iff₀ (by norm_num : (0:ℝ) < 980),
      (by norm_num : (4:ℝ) * 980 = 3920)]
    exact key

/-- The condition `2 |t| ≤ r` is needed: for `q = 2 s` with `s ≥ 2`, `r = 2`, `k = 0` and
`t = 2` (from `c = 1`, `d = 0`), the reduced amplitude is `0`. -/
theorem shorOutcome_condition_needed (s : ℕ) (hs : 2 ≤ s) :
    reducedAmp (2 * s) 2 0 2 = 0 := by
  have hs0 : s ≠ 0 := by omega
  have hcs0 : ((s:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hs0
  have hcs2 : (2:ℂ) * ((s:ℕ):ℂ) ≠ 0 := mul_ne_zero (by norm_num) hcs0
  have hbound : (2 * s - 0 - 1) / 2 + 1 = s := by omega
  have hω : (Complex.exp (2 * Real.pi * Complex.I / ((s:ℕ):ℂ))) ^ s = 1 := by
    rw [← Complex.exp_nat_mul]
    have e : ((s:ℕ):ℂ) * (2 * Real.pi * Complex.I / ((s:ℕ):ℂ)) =
        2 * Real.pi * Complex.I := by
      rw [← mul_div_assoc, div_eq_iff hcs0]
      ring
    rw [e, Complex.exp_two_pi_mul_I]
  have hω1 : Complex.exp (2 * Real.pi * Complex.I / ((s:ℕ):ℂ)) ≠ 1 := by
    intro hcon
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hcon
    have hX : (2:ℂ) * Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
        Complex.I_ne_zero
    have h2 : (2:ℂ) * Real.pi * Complex.I
        = ((n:ℂ) * ((2:ℂ) * Real.pi * Complex.I)) * ((s:ℕ):ℂ) :=
      (div_eq_iff hcs0).mp hn
    have hXX : (2:ℂ) * Real.pi * Complex.I * 1
        = (2:ℂ) * Real.pi * Complex.I * ((n:ℂ) * ((s:ℕ):ℂ)) := by
      conv_lhs => rw [h2]
      ring
    have h1 : (1:ℂ) = (n:ℂ) * ((s:ℕ):ℂ) := mul_left_cancel₀ hX hXX
    have h1Z : (1:ℤ) = n * ((s:ℕ):ℤ) := by exact_mod_cast h1
    have hdvdZ : ((s:ℕ):ℤ) ∣ ((1:ℕ):ℤ) := ⟨n, by push_cast; rw [h1Z]; ring⟩
    have hdvdN : s ∣ 1 := Int.ofNat_dvd.mp hdvdZ
    have hs1 : s = 1 := Nat.dvd_one.mp hdvdN
    omega
  have hterm : ∀ b ∈ Finset.range s, Complex.exp
      (2 * Real.pi * Complex.I * ((b:ℕ):ℂ) * ((2:ℤ):ℂ) / (((2*s:ℕ)):ℂ)) =
      (Complex.exp (2 * Real.pi * Complex.I / ((s:ℕ):ℂ))) ^ b := by
    intro b _
    have e : (2 * Real.pi * Complex.I * ((b:ℕ):ℂ) * ((2:ℤ):ℂ) / (((2*s:ℕ)):ℂ)) =
        ((b:ℕ):ℂ) * (2 * Real.pi * Complex.I / ((s:ℕ):ℂ)) := by
      push_cast
      rw [← mul_div_assoc, div_eq_div_iff hcs2 hcs0]
      ring
    rw [e, Complex.exp_nat_mul]
  have hsum : ∑ b ∈ Finset.range s,
      (Complex.exp (2 * Real.pi * Complex.I / ((s:ℕ):ℂ))) ^ b = 0 := by
    have hgeom := geom_sum_mul (Complex.exp (2 * Real.pi * Complex.I / ((s:ℕ):ℂ))) s
    rw [hω] at hgeom
    have h0 : (∑ b ∈ Finset.range s,
        (Complex.exp (2 * Real.pi * Complex.I / ((s:ℕ):ℂ))) ^ b) *
        (Complex.exp (2 * Real.pi * Complex.I / ((s:ℕ):ℂ)) - 1) = 0 := by
      simpa using hgeom
    exact (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hω1)
  simp only [reducedAmp]
  rw [hbound, Finset.sum_congr rfl (fun b hb => hterm b hb), hsum, mul_zero]

#print axioms Cslib.Shor.transformedState_apply
#print axioms Cslib.Shor.outcomeProb_eq_reducedAmp
#print axioms Cslib.Shor.outcomeProb_of_dvd
#print axioms Cslib.Shor.exists_le_sq_mul_norm_reducedAmp_sq
#print axioms Cslib.Shor.exists_le_outcomeProb_of_two_mul_abs_le
#print axioms Cslib.Shor.exists_one_div_three_mul_sq_le_outcomeProb

end CslibTest.Shor.OutcomeBoundTests
