/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balazard's inequality, Bordellès's integral lemma, and an elementary Mertens bound

This module proves three self-contained analytic and arithmetic tools used in explicit bounds for
the summatory Möbius functions:

* `balazard_lemma5`: Balazard (2012), Proposition 14 / Bordellès (2015), Lemma 5, bounding
  $x |m(x)|$ in terms of $|M(x)|$ and $\frac{1}{x} \int_1^x |M(t)|\,dt + \frac{8}{3}$ for $x \ge 1$.
* `bordelles_lemma6`: Bordellès (2015), Lemma 6, explicitly bounding
  $\int_a^x t (\log t)^{-\alpha}\,dt$ for $x \ge a > 1$ and $\alpha > 0$.
* `abs_mertensSum_le_three_tenths`: $|M(x)| \le 0.3 x$ for $x \ge 40$ via $n \leftrightarrow 2n$
  cancellation of odd integers.
-/

open Filter Finset MeasureTheory Real Set Topology ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace MetaMathlibExt.BalazardBordelles

/-- **Summatory Möbius (Mertens) function.** For a real number $x$,
$M(x) = \sum_{1 \le n \le \lfloor x \rfloor} \mu(n)$, where $\mu$ is the Möbius function and
the sum is empty when $x < 1$. -/
@[expose] public noncomputable def mertensSum (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ)

/-- **Weighted summatory Möbius function.** For a real number $x$,
$m(x) = \sum_{1 \le n \le \lfloor x \rfloor} \frac{\mu(n)}{n}$, where $\mu$ is the Möbius
function and the sum is empty when $x < 1$. -/
@[expose] public noncomputable def moebiusDivSum (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) / n

private noncomputable abbrev M : ℝ → ℝ := mertensSum
private noncomputable abbrev m : ℝ → ℝ := moebiusDivSum

-- MacLeod's function `φ_k(x) = k ∑_{1 ≤ j ≤ ⌊x⌋₊} (1 - j / x)^{k - 1}` for `k ≥ 1`.
private noncomputable def phiM (k : ℕ) (x : ℝ) : ℝ :=
  (k : ℝ) * ∑ j ∈ Finset.Icc 1 ⌊x⌋₊, (1 - (j : ℝ) / x) ^ (k - 1)

-- Balazard's auxiliary kernel `ε₁(x)`.
private noncomputable def eps1 (x : ℝ) : ℝ :=
  let r := Int.fract x
  1 / 3 - 1 / (3 * x) +
    (4 / 3) * (r ^ 3 - (3 / 2) * r ^ 2 + (1 / 2) * r) / x ^ 2 -
    (1 / 3) * (r ^ 4 - 2 * r ^ 3 + r ^ 2) / x ^ 3

-- Continuous derivative `ε₁'(x) = (((2{x} - 1) x - {x}({x} - 1)) / x²)²` on `(0, ∞)`.
private noncomputable def eps1Deriv (x : ℝ) : ℝ :=
  let r := Int.fract x
  (((2 * r - 1) * x - r * (r - 1)) / x ^ 2) ^ 2

private lemma abs_moebius_le_one (n : ℕ) : |(μ n : ℝ)| ≤ 1 := by
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    push_cast
    simp
  · have h0 : μ n = 0 := by
      unfold ArithmeticFunction.moebius
      simp [h]
    simp [h0]

private lemma sum_moebius_divisors_eq_zero {r : ℕ} (hr1 : r ≠ 1) (hr0 : r ≠ 0) :
    ∑ n ∈ r.divisors, (μ n : ℝ) = 0 := by
  have hZ : ∑ n ∈ r.divisors, (μ n : ℤ) = 0 := by
    have h := congr_arg (fun f : ArithmeticFunction ℤ => f r)
      ArithmeticFunction.moebius_mul_coe_zeta
    simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply, hr1, ↓reduceIte,
      ArithmeticFunction.natCoe_apply] at h
    rw [← h, Nat.sum_divisorsAntidiagonal
      (fun d e => (μ d : ℤ) * ((ArithmeticFunction.zeta e : ℕ) : ℤ))]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdiv0 : r / d ≠ 0 :=
      Nat.div_ne_zero_iff.mpr ⟨ne_zero_of_dvd_ne_zero hr0 (Nat.dvd_of_mem_divisors hd),
        Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) (Nat.dvd_of_mem_divisors hd)⟩
    simp [ArithmeticFunction.zeta_apply, hdiv0]
  exact_mod_cast hZ

/-! ### Step 1: MacLeod's Möbius identity `∑_{n ≤ x} μ(n) φ_k(x/n) = k (1 - 1/x)^{k - 1}` -/

private lemma sum_moebius_phiM (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) * phiM k (x / n) =
      (k : ℝ) * (1 - 1 / x) ^ (k - 1) := by
  have hx0 : 0 < x := by linarith
  have h1 : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) * phiM k (x / n) =
      (k : ℝ) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ∑ j ∈ Finset.Icc 1 ⌊x / n⌋₊, (μ n : ℝ) * (1 - ((n * j : ℕ) : ℝ) / x) ^ (k - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    unfold phiM
    rw [← mul_assoc, mul_comm (μ n : ℝ) (k : ℝ), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    congr 2
    field_simp
  rw [h1]
  congr 1
  have hswap : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      ∑ j ∈ Finset.Icc 1 ⌊x / n⌋₊, (μ n : ℝ) * (1 - ((n * j : ℕ) : ℝ) / x) ^ (k - 1) =
      ∑ r ∈ Finset.Icc 1 ⌊x⌋₊,
        (∑ n ∈ r.divisors, (μ n : ℝ)) * (1 - (r : ℝ) / x) ^ (k - 1) := by
    let S := (Finset.Icc 1 ⌊x⌋₊).sigma fun n => Finset.Icc 1 ⌊x / n⌋₊
    let T := (Finset.Icc 1 ⌊x⌋₊).sigma fun r => r.divisors
    have hL : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ∑ j ∈ Finset.Icc 1 ⌊x / n⌋₊, (μ n : ℝ) * (1 - ((n * j : ℕ) : ℝ) / x) ^ (k - 1) =
        ∑ p ∈ S, (μ p.1 : ℝ) * (1 - ((p.1 * p.2 : ℕ) : ℝ) / x) ^ (k - 1) :=
      (Finset.sum_sigma (Finset.Icc 1 ⌊x⌋₊) (fun n => Finset.Icc 1 ⌊x / n⌋₊)
        (fun p => (μ p.1 : ℝ) * (1 - ((p.1 * p.2 : ℕ) : ℝ) / x) ^ (k - 1))).symm
    have hR : ∑ r ∈ Finset.Icc 1 ⌊x⌋₊,
        (∑ n ∈ r.divisors, (μ n : ℝ)) * (1 - (r : ℝ) / x) ^ (k - 1) =
        ∑ q ∈ T, (μ q.2 : ℝ) * (1 - (q.1 : ℝ) / x) ^ (k - 1) := by
      rw [Finset.sum_sigma (Finset.Icc 1 ⌊x⌋₊) (fun r => r.divisors)
        (fun q => (μ q.2 : ℝ) * (1 - (q.1 : ℝ) / x) ^ (k - 1))]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_mul _ _ _
    rw [hL, hR]
    refine Finset.sum_nbij' (fun p => ⟨p.1 * p.2, p.1⟩) (fun q => ⟨q.2, q.1 / q.2⟩) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S, T, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨hn1, _⟩, ⟨hj1, hj2⟩⟩ := hp
      have hn0 : (0 : ℝ) < p.1 := by exact_mod_cast hn1
      have hprod_pos : 1 ≤ p.1 * p.2 := Nat.mul_pos hn1 hj1
      have hj_le : (p.2 : ℝ) ≤ x / p.1 := (Nat.le_floor_iff (by positivity)).mp hj2
      have hprod_le : p.1 * p.2 ≤ ⌊x⌋₊ := by
        rw [Nat.le_floor_iff hx0.le]
        push_cast
        have := (le_div_iff₀ hn0).mp hj_le
        linarith
      exact ⟨⟨hprod_pos, hprod_le⟩, dvd_mul_right p.1 p.2, by omega⟩
    · intro q hq
      simp only [S, T, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hq ⊢
      obtain ⟨⟨hr1, hr2⟩, ⟨hdvd, _⟩⟩ := hq
      have hq2_pos : 1 ≤ q.2 := Nat.pos_of_dvd_of_pos hdvd hr1
      have hq2_le : q.2 ≤ q.1 := Nat.le_of_dvd hr1 hdvd
      have hdiv_pos : 1 ≤ q.1 / q.2 := Nat.div_pos hq2_le hq2_pos
      have hmul : q.2 * (q.1 / q.2) = q.1 := Nat.mul_div_cancel' hdvd
      have hq1_le : (q.1 : ℝ) ≤ x := (Nat.le_floor_iff hx0.le).mp hr2
      have hdiv_le : q.1 / q.2 ≤ ⌊x / q.2⌋₊ := by
        rw [Nat.le_floor_iff (by positivity)]
        rw [le_div_iff₀ (by exact_mod_cast hq2_pos : (0 : ℝ) < q.2)]
        have : ((q.1 / q.2 : ℕ) : ℝ) * (q.2 : ℝ) = (q.1 : ℝ) := by
          exact_mod_cast (mul_comm q.2 (q.1 / q.2) ▸ hmul)
        linarith
      exact ⟨⟨hq2_pos, le_trans hq2_le hr2⟩, ⟨hdiv_pos, hdiv_le⟩⟩
    · intro p hp
      simp only [S, Finset.mem_sigma, Finset.mem_Icc] at hp
      exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left p.2 hp.1.1))
    · intro q hq
      simp only [T, Finset.mem_sigma, Nat.mem_divisors] at hq
      exact Sigma.ext (Nat.mul_div_cancel' hq.2.1) (heq_of_eq rfl)
    · intro _ _; rfl
  rw [hswap]
  have h1mem : 1 ∈ Finset.Icc 1 ⌊x⌋₊ :=
    Finset.mem_Icc.mpr ⟨le_rfl, (Nat.le_floor_iff hx0.le).mpr (by simpa using hx)⟩
  rw [Finset.sum_eq_single 1]
  · simp
  · intro r hr hr1
    have hr0 : r ≠ 0 := by have := (Finset.mem_Icc.mp hr).1; omega
    rw [sum_moebius_divisors_eq_zero hr1 hr0, zero_mul]
  · intro h; exact absurd h1mem h

/-! ### Step 2: Polynomial formulas for `φ_3`, `φ_4` and `4/3 φ_3 - 1/3 φ_4 = x - 1 - ε₁` -/

private lemma sum_Icc_nat_powers (N : ℕ) :
    (∑ j ∈ Finset.Icc 1 N, (j : ℝ) = (N : ℝ) * (N + 1) / 2) ∧
    (∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ 2 = (N : ℝ) * (N + 1) * (2 * N + 1) / 6) ∧
    (∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ 3 = ((N : ℝ) * (N + 1) / 2) ^ 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [hsplit, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem,
      ih.1, ih.2.1, ih.2.2]
    refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> ring

private lemma phi3_phi4_comb {x : ℝ} (hx : 1 ≤ x) :
    (4 / 3 : ℝ) * phiM 3 x - (1 / 3 : ℝ) * phiM 4 x = x - 1 - eps1 x := by
  have hx0 : 0 < x := by linarith
  set N : ℕ := ⌊x⌋₊ with hN_def
  set r : ℝ := Int.fract x with hr_def
  have hNr : (N : ℝ) = x - r := by
    have hfl : (⌊x⌋ : ℝ) = (N : ℝ) := by
      rw [hN_def, ← Int.cast_natCast, Int.natCast_floor_eq_floor hx0.le]
    rw [hr_def, Int.fract, hfl]
    ring
  have ⟨hs1, hs2, hs3⟩ := sum_Icc_nat_powers N
  have hphi3 : phiM 3 x = 3 * ((N : ℝ) - 2 / x * ∑ j ∈ Finset.Icc 1 N, (j : ℝ) +
      1 / x ^ 2 * ∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ 2) := by
    unfold phiM
    rw [← hN_def]
    push_cast
    congr 1
    have hexp : ∀ j : ℕ, (1 - (j : ℝ) / x) ^ 2 =
        1 - (2 / x) * (j : ℝ) + (1 / x ^ 2) * (j : ℝ) ^ 2 := fun j => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  have hphi4 : phiM 4 x = 4 * ((N : ℝ) - 3 / x * ∑ j ∈ Finset.Icc 1 N, (j : ℝ) +
      3 / x ^ 2 * ∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ 2 -
      1 / x ^ 3 * ∑ j ∈ Finset.Icc 1 N, (j : ℝ) ^ 3) := by
    unfold phiM
    rw [← hN_def]
    push_cast
    congr 1
    have hexp : ∀ j : ℕ, (1 - (j : ℝ) / x) ^ 3 =
        1 - (3 / x) * (j : ℝ) + (3 / x ^ 2) * (j : ℝ) ^ 2 - (1 / x ^ 3) * (j : ℝ) ^ 3 :=
      fun j => by ring
    simp only [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  rw [hphi3, hphi4, hs1, hs2, hs3, hNr]
  unfold eps1
  rw [← hr_def]
  field_simp
  ring

/-! ### Step 3: `eps1` is `C¹` with `eps1Deriv` and `0 ≤ eps1Deriv t ≤ 1 / t²` on `t ≥ 1` -/

private lemma eps1_one : eps1 1 = 0 := by
  unfold eps1
  rw [Int.fract_one]
  norm_num

private lemma eps1Deriv_nonneg (t : ℝ) : 0 ≤ eps1Deriv t := sq_nonneg _

private lemma eps1Deriv_le_inv_sq {t : ℝ} (ht : 1 ≤ t) : eps1Deriv t ≤ 1 / t ^ 2 := by
  unfold eps1Deriv
  set r := Int.fract t
  have hr0 : 0 ≤ r := Int.fract_nonneg t
  have hr1 : r < 1 := Int.fract_lt_one t
  have hbound : |(2 * r - 1) * t - r * (r - 1)| ≤ t := by
    rw [abs_le]
    constructor <;> nlinarith
  have ht0 : 0 < t := by linarith
  have h1 : |((2 * r - 1) * t - r * (r - 1)) / t ^ 2| ≤ 1 / t := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos ht0)]
    calc |(2 * r - 1) * t - r * (r - 1)| / t ^ 2 ≤ t / t ^ 2 :=
          div_le_div_of_nonneg_right hbound (sq_nonneg t)
      _ = 1 / t := by field_simp
  have hsq : (((2 * r - 1) * t - r * (r - 1)) / t ^ 2) ^ 2 ≤ (1 / t) ^ 2 := by
    rw [← sq_abs (((2 * r - 1) * t - r * (r - 1)) / t ^ 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  simpa [div_pow, one_pow] using hsq

/-- Explicit piecewise polynomial `eps1On k t` agreeing with `eps1 t` on `[k, k+1]`. -/
private noncomputable def eps1On (k : ℤ) (t : ℝ) : ℝ :=
  let r := t - (k : ℝ)
  1 / 3 - 1 / (3 * t) +
    (4 / 3) * (r ^ 3 - (3 / 2) * r ^ 2 + (1 / 2) * r) / t ^ 2 -
    (1 / 3) * (r ^ 4 - 2 * r ^ 3 + r ^ 2) / t ^ 3

private lemma eps1_eq_eps1On {k : ℤ} {t : ℝ} (ht1 : (k : ℝ) ≤ t) (ht2 : t < (k : ℝ) + 1) :
    eps1 t = eps1On k t := by
  have hfl : ⌊t⌋ = k := Int.floor_eq_iff.mpr ⟨ht1, ht2⟩
  unfold eps1 eps1On
  simp [Int.fract, hfl]

private lemma eps1_eq_eps1On_right (k : ℤ) : eps1 ((k : ℝ) + 1) = eps1On k ((k : ℝ) + 1) := by
  unfold eps1 eps1On
  have hfr : Int.fract ((k : ℝ) + 1) = 0 := by
    rw [show (k : ℝ) + 1 = ((k + 1 : ℤ) : ℝ) by push_cast; ring, Int.fract_intCast]
  simp only [hfr]
  ring

private lemma hasDerivAt_eps1On (k : ℤ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (eps1On k) ((((2 * (t - k) - 1) * t - (t - k) * ((t - k) - 1)) / t ^ 2) ^ 2) t := by
  let r : ℝ → ℝ := fun u => u - (k : ℝ)
  have hr : HasDerivAt r 1 t := (hasDerivAt_id t).sub_const (k : ℝ)
  have h1 : HasDerivAt (fun u : ℝ => 1 / 3 - 1 / (3 * u)) (1 / (3 * t ^ 2)) t := by
    have hu : HasDerivAt (fun u : ℝ => 3 * u) 3 t := by simpa using (hasDerivAt_id t).const_mul 3
    have hd := (hasDerivAt_const t (1 : ℝ)).div hu (mul_ne_zero three_ne_zero ht)
    exact (hd.const_sub (1 / 3 : ℝ)).congr_deriv (by field_simp; ring)
  have hnum2 : HasDerivAt (fun u : ℝ => (4 / 3 : ℝ) * (r u ^ 3 - (3 / 2) * r u ^ 2 + (1 / 2) * r u))
      ((4 / 3 : ℝ) * (3 * r t ^ 2 - 3 * r t + 1 / 2)) t := by
    have hp3 : HasDerivAt (fun u => r u ^ 3) (3 * r t ^ 2) t :=
      (hr.pow 3).congr_deriv (by ring)
    have hp2 : HasDerivAt (fun u => (3 / 2 : ℝ) * r u ^ 2) (3 * r t) t :=
      ((hr.pow 2).const_mul (3 / 2 : ℝ)).congr_deriv (by ring)
    have hp1 : HasDerivAt (fun u => (1 / 2 : ℝ) * r u) (1 / 2 : ℝ) t :=
      (hr.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    exact (((hp3.sub hp2).add hp1).const_mul (4 / 3 : ℝ)).congr_deriv (by ring)
  have h2 : HasDerivAt
      (fun u : ℝ => (4 / 3 : ℝ) * (r u ^ 3 - (3 / 2) * r u ^ 2 + (1 / 2) * r u) / u ^ 2)
      (((4 / 3 : ℝ) * (3 * r t ^ 2 - 3 * r t + 1 / 2) * t ^ 2 -
        (4 / 3 : ℝ) * (r t ^ 3 - (3 / 2) * r t ^ 2 + (1 / 2) * r t) * (2 * t)) /
      (t ^ 2) ^ 2) t := by
    have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    exact hnum2.div hsq (pow_ne_zero 2 ht)
  have hnum3 : HasDerivAt (fun u : ℝ => (1 / 3 : ℝ) * (r u ^ 4 - 2 * r u ^ 3 + r u ^ 2))
      ((1 / 3 : ℝ) * (4 * r t ^ 3 - 6 * r t ^ 2 + 2 * r t)) t := by
    have hp4 : HasDerivAt (fun u => r u ^ 4) (4 * r t ^ 3) t :=
      (hr.pow 4).congr_deriv (by ring)
    have hp3 : HasDerivAt (fun u => 2 * r u ^ 3) (6 * r t ^ 2) t :=
      ((hr.pow 3).const_mul 2).congr_deriv (by ring)
    have hp2 : HasDerivAt (fun u => r u ^ 2) (2 * r t) t :=
      (hr.pow 2).congr_deriv (by ring)
    exact (((hp4.sub hp3).add hp2).const_mul (1 / 3 : ℝ)).congr_deriv (by ring)
  have h3 : HasDerivAt (fun u : ℝ => (1 / 3 : ℝ) * (r u ^ 4 - 2 * r u ^ 3 + r u ^ 2) / u ^ 3)
      (((1 / 3 : ℝ) * (4 * r t ^ 3 - 6 * r t ^ 2 + 2 * r t) * t ^ 3 -
        (1 / 3 : ℝ) * (r t ^ 4 - 2 * r t ^ 3 + r t ^ 2) * (3 * t ^ 2)) / (t ^ 3) ^ 2) t := by
    have hcu : HasDerivAt (fun u : ℝ => u ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
    exact hnum3.div hcu (pow_ne_zero 3 ht)
  exact ((h1.add h2).sub h3).congr_deriv (by simp only [r]; field_simp; ring)

private lemma integral_eps1Deriv_on_Icc (k : ℤ) {a b : ℝ} (ha : (k : ℝ) ≤ a) (hab : a ≤ b)
    (hb : b ≤ (k : ℝ) + 1) (ha0 : 0 < a) :
    ∫ t in a..b, eps1Deriv t = eps1 b - eps1 a := by
  have hftc : ∫ t in a..b,
      ((((2 * (t - k) - 1) * t - (t - k) * ((t - k) - 1)) / t ^ 2) ^ 2) =
      eps1On k b - eps1On k a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [uIcc_of_le hab] at ht
      exact hasDerivAt_eps1On k (ne_of_gt (lt_of_lt_of_le ha0 ht.1))
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hab]
      refine ContinuousOn.pow ?_ 2
      refine ContinuousOn.div ?_ (continuousOn_pow 2) fun t ht =>
        pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le ha0 ht.1))
      fun_prop
  have ha_eq : eps1 a = eps1On k a := by
    rcases eq_or_lt_of_le (le_trans hab hb) with h | h
    · rw [h]; exact eps1_eq_eps1On_right k
    · exact eps1_eq_eps1On ha h
  have hb_eq : eps1 b = eps1On k b := by
    rcases eq_or_lt_of_le hb with h | h
    · rw [h]; exact eps1_eq_eps1On_right k
    · exact eps1_eq_eps1On (le_trans ha hab) h
  rw [ha_eq, hb_eq, ← hftc]
  apply intervalIntegral.integral_congr_ae
  have hne : ∀ᵐ t ∂volume, t ≠ (k : ℝ) + 1 := by
    simp [ae_iff]
  filter_upwards [hne] with t ht hmem
  rw [uIoc_of_le hab] at hmem
  have hlt : t < (k : ℝ) + 1 := lt_of_le_of_ne (le_trans hmem.2 hb) ht
  have hge : (k : ℝ) ≤ t := le_trans ha hmem.1.le
  have hfl : ⌊t⌋ = k := Int.floor_eq_iff.mpr ⟨hge, hlt⟩
  unfold eps1Deriv
  simp [Int.fract, hfl]

private lemma measurable_eps1Deriv : Measurable eps1Deriv := by
  unfold eps1Deriv
  have hfr : Measurable (Int.fract : ℝ → ℝ) := measurable_fract
  fun_prop

private lemma intervalIntegrable_eps1Deriv {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable eps1Deriv volume a b := by
  have hdom : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a b := intervalIntegrable_const
  rw [intervalIntegrable_iff] at hdom ⊢
  refine hdom.mono' measurable_eps1Deriv.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [uIoc_of_le hab] at ht
  have ht1 : 1 ≤ t := le_trans ha ht.1.le
  rw [Real.norm_eq_abs, abs_of_nonneg (eps1Deriv_nonneg t)]
  calc eps1Deriv t ≤ 1 / t ^ 2 := eps1Deriv_le_inv_sq ht1
    _ ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith

/-- FTC for `eps1` on any `[1, y]` with `y ≥ 1`: `∫ t in 1..y, eps1Deriv t = eps1 y`. -/
private lemma integral_eps1Deriv_eq_eps1 {y : ℝ} (hy : 1 ≤ y) :
    ∫ t in (1 : ℝ)..y, eps1Deriv t = eps1 y := by
  suffices ∀ n : ℕ, ∀ y : ℝ, 1 ≤ y → ⌊y⌋₊ ≤ n → ∫ t in (1 : ℝ)..y, eps1Deriv t = eps1 y by
    exact this ⌊y⌋₊ y hy le_rfl
  intro n
  induction n with
  | zero =>
    intro y hy h0
    have : 1 ≤ ⌊y⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hy)
    omega
  | succ n ih =>
    intro y hy hle
    by_cases hn : n = 0
    · subst hn
      have hy2 : y < 2 := by
        have := Nat.lt_floor_add_one y
        have hfl : (⌊y⌋₊ : ℝ) ≤ 1 := by exact_mod_cast hle
        linarith
      have h := integral_eps1Deriv_on_Icc (1 : ℤ) (a := 1) (b := y)
        (by norm_num) hy (by norm_num; linarith) zero_lt_one
      rwa [eps1_one, sub_zero] at h
    · have hn_pos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      have hn_succ_ge : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      have h_nat : ∫ t in (1 : ℝ)..((n + 1 : ℕ) : ℝ), eps1Deriv t = eps1 ((n + 1 : ℕ) : ℝ) := by
        have ha := ih (n : ℝ) hn1 (by simp)
        have hb := integral_eps1Deriv_on_Icc (n : ℤ) (a := (n : ℝ)) (b := ((n + 1 : ℕ) : ℝ))
          (by norm_num) hn_succ_ge (by push_cast; linarith) (by linarith)
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_eps1Deriv le_rfl hn1)
          (intervalIntegrable_eps1Deriv hn1 hn_succ_ge)
        rw [← hadd, ha, hb]; ring
      by_cases hyn : y ≤ ((n + 1 : ℕ) : ℝ)
      · rcases eq_or_lt_of_le hyn with rfl | hlt
        · exact h_nat
        · have hfl : ⌊y⌋₊ ≤ n := by
            by_contra hgt
            push Not at hgt
            have h1 : ((n + 1 : ℕ) : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast hgt
            have h2 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
            linarith
          exact ih y hy hfl
      · push Not at hyn
        have hn1' : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by linarith
        have hy_le : y ≤ ((n + 1 : ℤ) : ℝ) + 1 := by
          have := Nat.lt_floor_add_one y
          have hfl : (⌊y⌋₊ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hle
          push_cast at hfl ⊢
          linarith
        have h2 := integral_eps1Deriv_on_Icc (n + 1 : ℤ) (a := ((n + 1 : ℕ) : ℝ)) (b := y)
          (by push_cast; linarith) hyn.le hy_le (by linarith)
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_eps1Deriv le_rfl hn1')
          (intervalIntegrable_eps1Deriv hn1' hyn.le)
        rw [← hadd, h_nat, h2]; ring

/-! ### Step 4: Balazard's Lemma 5 (`x |m(x)| ≤ |M(x)| + (1/x) ∫_1^x |M(t)| dt + 8/3`) -/

/-- **Balazard's inequality relating weighted and unweighted Möbius sums.** Let
$M(x) = \sum_{1 \le n \le \lfloor x \rfloor} \mu(n)$ (`mertensSum`) and
$m(x) = \sum_{1 \le n \le \lfloor x \rfloor} \mu(n)/n$ (`moebiusDivSum`).
For every real $x \ge 1$,
$$x |m(x)| \le |M(x)| + \frac{1}{x} \int_1^x |M(t)|\,dt + \frac{8}{3}.$$

Source: Michel Balazard, *Elementary remarks on Möbius' function*, Proc. Steklov Inst. Math.
276 (2012), 33–39, Proposition 14; Olivier Bordellès, *Some Explicit Estimates for the Möbius
Function*, J. Integer Seq. 18 (2015), Article 15.11.1, Lemma 5. -/
public theorem balazard_lemma5 {x : ℝ} (hx : 1 ≤ x) :
    x * |moebiusDivSum x| ≤
      |mertensSum x| + (1 / x) * (∫ t in Set.Ioc (1 : ℝ) x, |mertensSum t|) + 8 / 3 := by
  change x * |m x| ≤ |M x| + (1 / x) * (∫ t in Set.Ioc (1 : ℝ) x, |M t|) + 8 / 3
  have hx0 : 0 < x := by linarith
  have hmain : x * m x - M x =
      (4 * (1 - 1 / x) ^ 2 - (4 / 3 : ℝ) * (1 - 1 / x) ^ 3) +
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) * eps1 (x / n) := by
    have hL : x * m x - M x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) * (x / n - 1) := by
      unfold m M moebiusDivSum mertensSum
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [hL]
    have hphi3 := sum_moebius_phiM 3 hx
    have hphi4 := sum_moebius_phiM 4 hx
    have hcomb : (4 / 3 : ℝ) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) * phiM 3 (x / n) -
        (1 / 3 : ℝ) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) * phiM 4 (x / n) =
        4 * (1 - 1 / x) ^ 2 - (4 / 3 : ℝ) * (1 - 1 / x) ^ 3 := by
      rw [hphi3, hphi4]; norm_num; ring
    rw [← hcomb, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hxn : 1 ≤ x / n := by
      rw [le_div_iff₀ (by exact_mod_cast hn1 : (0 : ℝ) < n)]
      have : (n : ℝ) ≤ x := (Nat.le_floor_iff hx0.le).mp (Finset.mem_Icc.mp hn).2
      linarith
    have hpt := phi3_phi4_comb hxn
    linarith [show (μ n : ℝ) * ((4 / 3 : ℝ) * phiM 3 (x / n) - (1 / 3 : ℝ) * phiM 4 (x / n)) =
      (μ n : ℝ) * (x / n - 1 - eps1 (x / n)) by rw [hpt]]
  have hrat : |4 * (1 - 1 / x) ^ 2 - (4 / 3 : ℝ) * (1 - 1 / x) ^ 3| ≤ 8 / 3 := by
    set s := 1 - 1 / x
    have hs0 : 0 ≤ s := by
      have : 1 / x ≤ 1 := div_le_one_of_le₀ hx hx0.le
      linarith
    have hs1 : s ≤ 1 := by
      have : 0 ≤ 1 / x := by positivity
      linarith
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg s, sq_nonneg (1 - s)]
  have hsum_int : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) * eps1 (x / n) =
      ∫ t in Set.Ioc (1 : ℝ) x, M (x / t) * eps1Deriv t := by
    have hterm : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (μ n : ℝ) * eps1 (x / n) =
          ∫ t in Set.Ioc (1 : ℝ) x, Set.indicator (Set.Ioc (1 : ℝ) (x / n))
            (fun t => (μ n : ℝ) * eps1Deriv t) t := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      have hxn : 1 ≤ x / n := by
        rw [le_div_iff₀ hn0]
        have : (n : ℝ) ≤ x := (Nat.le_floor_iff hx0.le).mp (Finset.mem_Icc.mp hn).2
        linarith
      have hxn_le : x / n ≤ x := div_le_self hx0.le (by exact_mod_cast hn1)
      rw [setIntegral_indicator measurableSet_Ioc, Set.Ioc_inter_Ioc, max_self, min_eq_right hxn_le,
        integral_const_mul, ← intervalIntegral.integral_of_le hxn, integral_eps1Deriv_eq_eps1 hxn]
    rw [Finset.sum_congr rfl hterm, ← integral_finsetSum]
    · refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1.le
      have hxt0 : 0 ≤ x / t := by positivity
      unfold M mertensSum
      rw [Finset.sum_mul]
      have hsub : Finset.Icc 1 ⌊x / t⌋₊ ⊆ Finset.Icc 1 ⌊x⌋₊ := by
        intro n hn
        simp only [Finset.mem_Icc] at hn ⊢
        refine ⟨hn.1, le_trans hn.2 ?_⟩
        exact Nat.floor_mono (div_le_self hx0.le ht.1.le)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hle : (n : ℝ) ≤ x / t := (Nat.le_floor_iff hxt0).mp (Finset.mem_Icc.mp hn).2
        have ht_le : t ≤ x / n := (le_div_iff₀ (by exact_mod_cast hn1 : (0 : ℝ) < n)).mpr
          (by rw [mul_comm]; exact (le_div_iff₀ ht0).mp hle)
        have hmem : t ∈ Set.Ioc (1 : ℝ) (x / n) := ⟨ht.1, ht_le⟩
        rw [Set.indicator_of_mem hmem]
      · intro n hn hnot
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hgt : x / t < n := by
          by_contra hle; push Not at hle
          exact hnot (Finset.mem_Icc.mpr ⟨hn1, (Nat.le_floor_iff hxt0).mpr hle⟩)
        have ht_gt : x / n < t := (div_lt_iff₀ (by exact_mod_cast hn1 : (0 : ℝ) < n)).mpr
          (by rw [mul_comm]; exact (div_lt_iff₀ ht0).mp hgt)
        have hnotmem : t ∉ Set.Ioc (1 : ℝ) (x / n) := fun h => not_lt_of_ge h.2 ht_gt
        rw [Set.indicator_of_notMem hnotmem]
    · intro n _
      have hInt : IntegrableOn eps1Deriv (Set.Ioc 1 x) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp
          (intervalIntegrable_eps1Deriv le_rfl hx)
      exact (hInt.const_mul (μ n : ℝ)).indicator measurableSet_Ioc
  have hM_meas : Measurable (fun u : ℝ => M u) := by
    have hfn : (fun u : ℝ => M u) =
        (fun k : ℤ => ∑ n ∈ Finset.Icc 1 k.toNat, (μ n : ℝ)) ∘ (Int.floor : ℝ → ℤ) := by
      ext u
      unfold M mertensSum
      have hfl : ⌊u⌋₊ = ⌊u⌋.toNat := by
        by_cases hu : 0 ≤ u
        · have := Int.natCast_floor_eq_floor hu
          omega
        · push Not at hu
          have h1 : ⌊u⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
          have h2 : ⌊u⌋ ≤ 0 := Int.floor_le_iff.mpr (by norm_num; linarith)
          omega
      simp [hfl]
    rw [hfn]
    exact (measurable_of_countable _).comp Int.measurable_floor
  have hM_div_int : IntegrableOn (fun t : ℝ => |M (x / t)| / t ^ 2) (Set.Ioc 1 x) := by
    have hdom : IntegrableOn (fun _ : ℝ => (⌊x⌋₊ : ℝ)) (Set.Ioc 1 x) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hmeas_div : Measurable (fun t : ℝ => |M (x / t)| / t ^ 2) :=
      ((continuous_abs.measurable.comp (hM_meas.comp (measurable_const.div measurable_id))).div
        (measurable_id.pow_const 2))
    refine hdom.mono' hmeas_div.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht1 : 1 ≤ t := ht.1.le
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (abs_nonneg _) (sq_nonneg t))]
    have hMt : |M (x / t)| ≤ (⌊x⌋₊ : ℝ) := by
      unfold M mertensSum
      calc |∑ n ∈ Finset.Icc 1 ⌊x / t⌋₊, (μ n : ℝ)|
          ≤ ∑ n ∈ Finset.Icc 1 ⌊x / t⌋₊, |(μ n : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊x / t⌋₊, (1 : ℝ) :=
            Finset.sum_le_sum fun n _ => abs_moebius_le_one n
        _ = (⌊x / t⌋₊ : ℝ) := by simp
        _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.floor_mono (div_le_self hx0.le ht1)
    calc |M (x / t)| / t ^ 2 ≤ |M (x / t)| := div_le_self (abs_nonneg _) (by nlinarith)
      _ ≤ (⌊x⌋₊ : ℝ) := hMt
  have hchg : ∫ t in Set.Ioc (1 : ℝ) x, |M (x / t)| / t ^ 2 =
      (1 / x) * ∫ u in Set.Ioc (1 : ℝ) x, |M u| := by
    have hcomp := integral_image_eq_integral_abs_deriv_smul (s := Set.Ioo (1 : ℝ) x)
      measurableSet_Ioo
      (f := fun u : ℝ => x / u) (f' := fun u : ℝ => -(x / u ^ 2))
      (g := fun t : ℝ => |M (x / t)| / t ^ 2)
      (fun u hu => by
        have hu' : u ≠ 0 := ne_of_gt (lt_trans zero_lt_one hu.1)
        exact ((hasDerivAt_const u x).div (hasDerivAt_id u) hu').hasDerivWithinAt.congr_deriv
          (by simp only [id_eq]; field_simp; ring))
      (fun u hu v hv heq => by
        have hu' : u ≠ 0 := ne_of_gt (lt_trans zero_lt_one hu.1)
        have hv' : v ≠ 0 := ne_of_gt (lt_trans zero_lt_one hv.1)
        have h1 := congr_arg (fun y => y * (u * v)) heq
        dsimp only at h1
        field_simp at h1
        exact h1.symm)
    have himg : (fun u : ℝ => x / u) '' Set.Ioo (1 : ℝ) x = Set.Ioo (1 : ℝ) x := by
      ext t; simp only [Set.mem_image, Set.mem_Ioo]
      constructor
      · rintro ⟨u, ⟨hu1, hux⟩, rfl⟩
        have hu0 : 0 < u := lt_trans zero_lt_one hu1
        exact ⟨(one_lt_div hu0).mpr hux, (div_lt_iff₀ hu0).mpr (by nlinarith)⟩
      · rintro ⟨ht1, htx⟩
        have ht0 : 0 < t := lt_trans zero_lt_one ht1
        refine ⟨x / t, ⟨(one_lt_div ht0).mpr htx, (div_lt_iff₀ ht0).mpr (by nlinarith)⟩, ?_⟩
        field_simp
    rw [himg] at hcomp
    rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, hcomp, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hu0 : 0 < u := lt_trans zero_lt_one hu.1
    rw [smul_eq_mul, abs_neg, abs_of_pos (div_pos hx0 (sq_pos_of_pos hu0))]
    have hdiv : x / (x / u) = u := by field_simp
    rw [hdiv]
    field_simp
  have hint_le : |∫ t in Set.Ioc (1 : ℝ) x, M (x / t) * eps1Deriv t| ≤
      (1 / x) * ∫ u in Set.Ioc (1 : ℝ) x, |M u| := by
    rw [← hchg]
    have hmeas_prod : Measurable (fun t : ℝ => |M (x / t) * eps1Deriv t|) :=
      continuous_abs.measurable.comp
        ((hM_meas.comp (measurable_const.div measurable_id)).mul measurable_eps1Deriv)
    have hint_abs : IntegrableOn (fun t : ℝ => |M (x / t) * eps1Deriv t|) (Set.Ioc 1 x) := by
      refine hM_div_int.mono' hmeas_prod.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (eps1Deriv_nonneg t)]
      calc |M (x / t)| * eps1Deriv t ≤ |M (x / t)| * (1 / t ^ 2) :=
            mul_le_mul_of_nonneg_left (eps1Deriv_le_inv_sq ht.1.le) (abs_nonneg _)
        _ = |M (x / t)| / t ^ 2 := by ring
    calc |∫ t in Set.Ioc (1 : ℝ) x, M (x / t) * eps1Deriv t|
        ≤ ∫ t in Set.Ioc (1 : ℝ) x, |M (x / t) * eps1Deriv t| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ t in Set.Ioc (1 : ℝ) x, |M (x / t)| / t ^ 2 := by
          refine setIntegral_mono_on hint_abs hM_div_int measurableSet_Ioc fun t ht => ?_
          rw [abs_mul, abs_of_nonneg (eps1Deriv_nonneg t)]
          calc |M (x / t)| * eps1Deriv t ≤ |M (x / t)| * (1 / t ^ 2) :=
                mul_le_mul_of_nonneg_left (eps1Deriv_le_inv_sq ht.1.le) (abs_nonneg _)
            _ = |M (x / t)| / t ^ 2 := by ring
  have hdiff : |x * m x - M x| ≤ (1 / x) * (∫ u in Set.Ioc (1 : ℝ) x, |M u|) + 8 / 3 := by
    rw [hmain, hsum_int]
    calc |(4 * (1 - 1 / x) ^ 2 - (4 / 3 : ℝ) * (1 - 1 / x) ^ 3) +
          ∫ t in Set.Ioc (1 : ℝ) x, M (x / t) * eps1Deriv t|
        ≤ |4 * (1 - 1 / x) ^ 2 - (4 / 3 : ℝ) * (1 - 1 / x) ^ 3| +
          |∫ t in Set.Ioc (1 : ℝ) x, M (x / t) * eps1Deriv t| := abs_add_le _ _
      _ ≤ 8 / 3 + (1 / x) * ∫ u in Set.Ioc (1 : ℝ) x, |M u| := add_le_add hrat hint_le
      _ = (1 / x) * (∫ u in Set.Ioc (1 : ℝ) x, |M u|) + 8 / 3 := by ring
  have htri : |x * m x| - |M x| ≤ |x * m x - M x| := abs_sub_abs_le_abs_sub (x * m x) (M x)
  rw [abs_mul, abs_of_pos hx0] at htri
  linarith

/-! ### Step 5: Bordellès's Lemma 6 (`∫_a^x t / (log t)^α dt ≤ C_α x² / (log x)^α`) -/

/-- **Bordellès's explicit bound for the logarithmic-power integral.** For real numbers
$a > 1$, $\alpha > 0$, and $x \ge a$,
$$\int_a^x \frac{t\,dt}{(\log t)^\alpha} \le
  \frac{1}{2\alpha}\left(\frac{\alpha}{(2e\log a)^{\alpha/(\alpha+1)}} +
    \alpha^{1/(\alpha+1)}\right)^{\alpha+1} \frac{x^2}{(\log x)^\alpha}.$$

Source: Olivier Bordellès, *Some Explicit Estimates for the Möbius Function*,
J. Integer Seq. 18 (2015), Article 15.11.1, Lemma 6. -/
public theorem bordelles_lemma6 {a α x : ℝ} (ha : 1 < a) (hα : 0 < α) (hx : a ≤ x) :
    ∫ t in Set.Ioc a x, t / (Real.log t) ^ α ≤
      ((α⁻¹ / 2) * (α / (2 * Real.exp 1 * Real.log a) ^ (α / (α + 1)) +
        α ^ (1 / (α + 1))) ^ (α + 1)) * x ^ 2 / (Real.log x) ^ α := by
  have hx1 : 1 < x := lt_of_lt_of_le ha hx
  have hx0 : 0 < x := by linarith
  have hlog_a : 0 < Real.log a := Real.log_pos ha
  have hlog_x : 0 < Real.log x := Real.log_pos hx1
  set b : ℝ := 1 + (α / (2 * Real.exp 1 * Real.log a)) ^ (α / (α + 1)) with hb_def
  have hb1 : 1 < b := by
    have : 0 < (α / (2 * Real.exp 1 * Real.log a)) ^ (α / (α + 1)) := by positivity
    linarith
  have hb0 : 0 < b := by linarith
  have hb_sub : 0 < b - 1 := by linarith
  have hlog_rpow : ∀ C > 0, Real.log x ≤ C * (Real.exp 1)⁻¹ * x ^ (1 / C) := by
    intro C hC
    have h1 : Real.log x / C ≤ Real.exp (Real.log x / C - 1) := by
      have := Real.add_one_le_exp (Real.log x / C - 1)
      linarith
    have h2 : Real.exp (Real.log x / C - 1) = (Real.exp 1)⁻¹ * x ^ (1 / C) := by
      rw [Real.exp_sub, div_eq_inv_mul, Real.rpow_def_of_pos hx0]
      congr 2; ring
    rw [h2] at h1
    have := (div_le_iff₀ hC).mp h1
    linarith
  have hpow_le : x ^ (2 / b) ≤
      (b * α / (2 * Real.exp 1 * (b - 1))) ^ α * x ^ 2 / (Real.log x) ^ α := by
    set C := b * α / (2 * (b - 1))
    have hC : 0 < C := by positivity
    have h1 := hlog_rpow C hC
    have hC1 : C * (Real.exp 1)⁻¹ = b * α / (2 * Real.exp 1 * (b - 1)) := by
      simp only [C]; field_simp
    rw [hC1] at h1
    have h2 := Real.rpow_le_rpow hlog_x.le h1 hα.le
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx0.le] at h2
    have hexp : 1 / C * α = 2 - 2 / b := by
      simp only [C]; field_simp
    rw [hexp, Real.rpow_sub hx0, Real.rpow_two] at h2
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_x α)]
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx0.le (2 / b))
    rw [mul_assoc, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx0 (2 / b)).ne'] at h3
    linarith
  set y : ℝ := max a (x ^ (1 / b))
  have hay : a ≤ y := le_max_left _ _
  have hyx : y ≤ x := max_le hx (by
    calc x ^ (1 / b) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1.le (by rw [div_le_one hb0]; exact hb1.le)
      _ = x := Real.rpow_one x)
  have hint_fn : ∀ u v : ℝ, a ≤ u → u ≤ v →
      IntervalIntegrable (fun t => t / (Real.log t) ^ α) volume u v := by
    intro u v hau huv
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le huv]
    refine ContinuousOn.div continuousOn_id ?_ fun t ht =>
      (Real.rpow_pos_of_pos (Real.log_pos (lt_of_lt_of_le ha (le_trans hau ht.1))) α).ne'
    have hsub : Set.Icc u v ⊆ ({0}ᶜ : Set ℝ) := fun t ht =>
      ne_of_gt (lt_trans zero_lt_one (lt_of_lt_of_le ha (le_trans hau ht.1)))
    exact (Real.continuousOn_log.mono hsub).rpow_const
      fun t ht => Or.inl (Real.log_pos (lt_of_lt_of_le ha (le_trans hau ht.1))).ne'
  rw [← intervalIntegral.integral_of_le hx,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hint_fn a y le_rfl hay) (hint_fn y x hay hyx)]
  have hp1 : ∫ t in a..y, t / (Real.log t) ^ α ≤
      (1 / 2 : ℝ) * (x ^ (2 / b) / (Real.log a) ^ α) := by
    by_cases hcase : x ^ (1 / b) ≤ a
    · have hy_eq : y = a := max_eq_left hcase
      rw [hy_eq, intervalIntegral.integral_same]
      positivity
    · push Not at hcase
      have hy_eq : y = x ^ (1 / b) := max_eq_right hcase.le
      rw [hy_eq]
      have hle : ∫ t in a..(x ^ (1 / b)), t / (Real.log t) ^ α ≤
          ∫ t in a..(x ^ (1 / b)), t / (Real.log a) ^ α := by
        apply intervalIntegral.integral_mono_on hcase.le (hint_fn a _ le_rfl hcase.le)
          ((continuous_id.div_const _).intervalIntegrable _ _)
        intro t ht
        apply div_le_div_of_nonneg_left (le_trans (by linarith) ht.1)
          (Real.rpow_pos_of_pos hlog_a α)
        exact Real.rpow_le_rpow hlog_a.le (Real.log_le_log (by linarith) ht.1) hα.le
      have heval : ∫ t in a..(x ^ (1 / b)), t / (Real.log a) ^ α =
          ((x ^ (1 / b)) ^ 2 - a ^ 2) / (2 * (Real.log a) ^ α) := by
        rw [intervalIntegral.integral_div, integral_id]
        ring
      have hsq : (x ^ (1 / b)) ^ 2 = x ^ (2 / b) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; push_cast; ring
      rw [heval, hsq] at hle
      have hden : 0 < 2 * (Real.log a) ^ α := by positivity
      calc ∫ t in a..(x ^ (1 / b)), t / (Real.log t) ^ α
          ≤ (x ^ (2 / b) - a ^ 2) / (2 * (Real.log a) ^ α) := hle
        _ ≤ x ^ (2 / b) / (2 * (Real.log a) ^ α) :=
            div_le_div_of_nonneg_right (by nlinarith [sq_nonneg a]) hden.le
        _ = (1 / 2 : ℝ) * (x ^ (2 / b) / (Real.log a) ^ α) := by ring
  have hp2 : ∫ t in y..x, t / (Real.log t) ^ α ≤
      (1 / 2 : ℝ) * (b ^ α * x ^ 2 / (Real.log x) ^ α) := by
    have hlogy : Real.log x / b ≤ Real.log y := by
      have h1 : x ^ (1 / b) ≤ y := le_max_right _ _
      have h2 : Real.log (x ^ (1 / b)) ≤ Real.log y :=
        Real.log_le_log (Real.rpow_pos_of_pos hx0 _) h1
      rwa [Real.log_rpow hx0, one_div_mul_eq_div] at h2
    have hle : ∫ t in y..x, t / (Real.log t) ^ α ≤
        ∫ t in y..x, t / (Real.log x / b) ^ α := by
      apply intervalIntegral.integral_mono_on hyx (hint_fn y x hay hyx)
        ((continuous_id.div_const _).intervalIntegrable _ _)
      intro t ht
      apply div_le_div_of_nonneg_left (le_trans (by linarith) ht.1)
        (Real.rpow_pos_of_pos (div_pos hlog_x hb0) α)
      exact Real.rpow_le_rpow (div_pos hlog_x hb0).le
        (le_trans hlogy (Real.log_le_log (by linarith) ht.1)) hα.le
    have heval : ∫ t in y..x, t / (Real.log x / b) ^ α =
        (x ^ 2 - y ^ 2) / (2 * (Real.log x / b) ^ α) := by
      rw [intervalIntegral.integral_div, integral_id]
      ring
    rw [heval] at hle
    have hden : 0 < 2 * (Real.log x / b) ^ α := by positivity
    calc ∫ t in y..x, t / (Real.log t) ^ α
        ≤ (x ^ 2 - y ^ 2) / (2 * (Real.log x / b) ^ α) := hle
      _ ≤ x ^ 2 / (2 * (Real.log x / b) ^ α) :=
          div_le_div_of_nonneg_right (by nlinarith [sq_nonneg y]) hden.le
      _ = (1 / 2 : ℝ) * (b ^ α * x ^ 2 / (Real.log x) ^ α) := by
          rw [Real.div_rpow hlog_x.le hb0.le]; field_simp
  have h1 : (1 / 2 : ℝ) * (x ^ (2 / b) / (Real.log a) ^ α) ≤
      (1 / 2 : ℝ) * (b ^ α * (α / (2 * Real.exp 1 * (b - 1) * Real.log a)) ^ α) *
        x ^ 2 / (Real.log x) ^ α := by
    have hdiv := div_le_div_of_nonneg_right hpow_le (Real.rpow_pos_of_pos hlog_a α).le
    have heq : (b * α / (2 * Real.exp 1 * (b - 1))) ^ α * x ^ 2 / (Real.log x) ^ α /
        (Real.log a) ^ α =
        b ^ α * (α / (2 * Real.exp 1 * (b - 1) * Real.log a)) ^ α * x ^ 2 / (Real.log x) ^ α := by
      have hba : b * α / (2 * Real.exp 1 * (b - 1)) =
          b * (α / (2 * Real.exp 1 * (b - 1))) := by ring
      have hden_eq : (α / (2 * Real.exp 1 * (b - 1))) ^ α / (Real.log a) ^ α =
          (α / (2 * Real.exp 1 * (b - 1) * Real.log a)) ^ α := by
        rw [← Real.div_rpow (by positivity) hlog_a.le]
        congr 1; ring
      rw [hba, Real.mul_rpow hb0.le (by positivity)]
      calc b ^ α * (α / (2 * Real.exp 1 * (b - 1))) ^ α * x ^ 2 / (Real.log x) ^ α /
            (Real.log a) ^ α
          = b ^ α * ((α / (2 * Real.exp 1 * (b - 1))) ^ α / (Real.log a) ^ α) *
            x ^ 2 / (Real.log x) ^ α := by ring
        _ = b ^ α * (α / (2 * Real.exp 1 * (b - 1) * Real.log a)) ^ α *
            x ^ 2 / (Real.log x) ^ α := by rw [hden_eq]
    rw [heq] at hdiv
    have hmul := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 1 / 2)
    calc (1 / 2 : ℝ) * (x ^ (2 / b) / (Real.log a) ^ α)
        ≤ (1 / 2 : ℝ) * (b ^ α * (α / (2 * Real.exp 1 * (b - 1) * Real.log a)) ^ α *
          x ^ 2 / (Real.log x) ^ α) := hmul
      _ = (1 / 2 : ℝ) * (b ^ α * (α / (2 * Real.exp 1 * (b - 1) * Real.log a)) ^ α) *
          x ^ 2 / (Real.log x) ^ α := by ring
  have hsum : (∫ t in a..y, t / (Real.log t) ^ α) + (∫ t in y..x, t / (Real.log t) ^ α) ≤
      (1 / 2 : ℝ) * (b ^ α * ((α / (2 * Real.exp 1 * (b - 1) * Real.log a)) ^ α + 1)) *
        x ^ 2 / (Real.log x) ^ α := by
    have hlin : (1 / 2 : ℝ) * (b ^ α * (α / (2 * Real.exp 1 * (b - 1) * Real.log a)) ^ α) *
          x ^ 2 / (Real.log x) ^ α +
        (1 / 2 : ℝ) * (b ^ α * x ^ 2 / (Real.log x) ^ α) =
        (1 / 2 : ℝ) * (b ^ α * ((α / (2 * Real.exp 1 * (b - 1) * Real.log a)) ^ α + 1)) *
          x ^ 2 / (Real.log x) ^ α := by ring
    linarith
  set w : ℝ := α / (2 * Real.exp 1 * Real.log a)
  have hw : 0 < w := by positivity
  have hcoeff : b ^ α * ((α / (2 * Real.exp 1 * (b - 1) * Real.log a)) ^ α + 1) =
      α⁻¹ * (α / (2 * Real.exp 1 * Real.log a) ^ (α / (α + 1)) + α ^ (1 / (α + 1))) ^ (α + 1) := by
    have hb_eq : b = 1 + w ^ (α / (α + 1)) := by simp [hb_def, w]
    have hb1_eq : b - 1 = w ^ (α / (α + 1)) := by linarith
    have hfrac : α / (2 * Real.exp 1 * (b - 1) * Real.log a) = w / (b - 1) := by
      simp only [w]; field_simp
    rw [hfrac, hb1_eq]
    have hq : w / w ^ (α / (α + 1)) = w ^ (1 / (α + 1)) := by
      conv_lhs => enter [1]; rw [← Real.rpow_one w]
      rw [← Real.rpow_sub hw]
      congr 1; field_simp; ring
    rw [hq, ← Real.rpow_mul hw.le, show (1 / (α + 1)) * α = α / (α + 1) by ring, hb_eq]
    have hlhs : (1 + w ^ (α / (α + 1))) ^ α * (w ^ (α / (α + 1)) + 1) =
        (1 + w ^ (α / (α + 1))) ^ (α + 1) := by
      rw [add_comm (w ^ (α / (α + 1))) 1, Real.rpow_add (by positivity), Real.rpow_one]
    rw [hlhs]
    have hrhs : α / (2 * Real.exp 1 * Real.log a) ^ (α / (α + 1)) + α ^ (1 / (α + 1)) =
        α ^ (1 / (α + 1)) * (1 + w ^ (α / (α + 1))) := by
      rw [mul_add, mul_one]
      have hw_split : w ^ (α / (α + 1)) =
          α ^ (α / (α + 1)) / (2 * Real.exp 1 * Real.log a) ^ (α / (α + 1)) := by
        simp only [w]
        exact Real.div_rpow hα.le (by positivity : 0 ≤ 2 * Real.exp 1 * Real.log a) (α / (α + 1))
      rw [hw_split, mul_div_assoc', ← Real.rpow_add hα]
      have hexp : 1 / (α + 1) + α / (α + 1) = 1 := by field_simp; ring
      rw [hexp, Real.rpow_one, add_comm]
    rw [hrhs, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hα.le]
    have hexp2 : 1 / (α + 1) * (α + 1) = 1 := by field_simp
    rw [hexp2, Real.rpow_one, ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
  calc (∫ t in a..y, t / (Real.log t) ^ α) + (∫ t in y..x, t / (Real.log t) ^ α)
      ≤ (1 / 2 : ℝ) * (b ^ α * ((α / (2 * Real.exp 1 * (b - 1) * Real.log a)) ^ α + 1)) *
          x ^ 2 / (Real.log x) ^ α := hsum
    _ = ((α⁻¹ / 2) * (α / (2 * Real.exp 1 * Real.log a) ^ (α / (α + 1)) +
          α ^ (1 / (α + 1))) ^ (α + 1)) * x ^ 2 / (Real.log x) ^ α := by
        rw [hcoeff]; ring


/-! ### Elementary `n ↔ 2n` Cancellation: `|M(x)| ≤ 0.3 x` for `x ≥ 40` -/

private lemma moebius_mul_four_eq_zero (k : ℕ) : μ (4 * k) = 0 := by
  unfold ArithmeticFunction.moebius
  have hns : ¬ Squarefree (4 * k) := by
    intro hsq
    have hdvd : 2 * 2 ∣ 4 * k := ⟨k, by ring⟩
    exact (by decide : ¬ IsUnit (2 : ℕ)) (hsq 2 hdvd)
  simp [hns]

private lemma moebius_two_mul_odd {m : ℕ} (hm : m % 2 = 1) : μ (2 * m) = -μ m := by
  have hcop : Nat.Coprime 2 m := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hm)
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
    ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  ring

/-- Exact `n ↔ 2n` odd-integer cancellation for the Mertens function:
`M(N) = ∑_{N/2 < n ≤ N, n odd} μ(n)`. -/
private lemma sum_moebius_eq_odd_upper (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) =
      ∑ n ∈ (Finset.Ioc (N / 2) N).filter (fun n => n % 2 = 1), (μ n : ℝ) := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N)
    (fun n : ℕ => n % 2 = 1) (fun n : ℕ => (μ n : ℝ))).symm
  have heven : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n % 2 = 1), (μ n : ℝ) =
      -∑ m ∈ (Finset.Icc 1 (N / 2)).filter (fun m => m % 2 = 1), (μ m : ℝ) := by
    have hbij : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n % 2 = 1), (μ n : ℝ) =
        ∑ m ∈ Finset.Icc 1 (N / 2), (μ (2 * m) : ℝ) := by
      symm
      refine Finset.sum_nbij (fun m => 2 * m) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_Icc, Finset.mem_filter] at hm ⊢
        omega
      · intro a _ b _ h; dsimp at h; omega
      · intro n hn
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
        refine ⟨n / 2, ?_, by dsimp; omega⟩
        simp only [Finset.mem_coe, Finset.mem_Icc]
        omega
      · intro m _; rfl
    rw [hbij, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (N / 2))
      (fun m : ℕ => m % 2 = 1) (fun m : ℕ => (μ (2 * m) : ℝ))]
    have hzero :
        ∑ m ∈ (Finset.Icc 1 (N / 2)).filter (fun m => ¬ m % 2 = 1), (μ (2 * m) : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      simp only [Finset.mem_filter] at hm
      have h4 : 2 * m = 4 * (m / 2) := by omega
      rw [h4, moebius_mul_four_eq_zero, Int.cast_zero]
    have hneg : ∑ m ∈ (Finset.Icc 1 (N / 2)).filter (fun m => m % 2 = 1), (μ (2 * m) : ℝ) =
        -∑ m ∈ (Finset.Icc 1 (N / 2)).filter (fun m => m % 2 = 1), (μ m : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      simp only [Finset.mem_filter] at hm
      rw [moebius_two_mul_odd hm.2, Int.cast_neg]
    rw [hzero, add_zero, hneg]
  have hsub : (Finset.Icc 1 (N / 2)).filter (fun m => m % 2 = 1) ⊆
      (Finset.Icc 1 N).filter (fun n => n % 2 = 1) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    omega
  have hsdiff : (Finset.Icc 1 N).filter (fun n => n % 2 = 1) \
      (Finset.Icc 1 (N / 2)).filter (fun m => m % 2 = 1) =
      (Finset.Ioc (N / 2) N).filter (fun n => n % 2 = 1) := by
    ext n
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hsd := Finset.sum_sdiff hsub (f := fun n : ℕ => (μ n : ℝ))
  rw [hsdiff] at hsd
  linarith

/-- **Elementary linear bound for the Mertens function.** Let
$M(x) = \sum_{1 \le n \le \lfloor x \rfloor} \mu(n)$ be the summatory Möbius function
(`mertensSum`). For every real $x \ge 40$, $|M(x)| \le 0.3 x$.

The proof pairs each odd integer $m \le \lfloor x \rfloor / 2$ with $2m$ (using
$\mu(2m) = -\mu(m)$ and $\mu(4k) = 0$) so that $M(x)$ reduces to the sum of $\mu(n)$ over
odd integers $n \in (\lfloor x \rfloor / 2, \lfloor x \rfloor]$, of which there are at most
$\lfloor x \rfloor / 4 + 2$. -/
public theorem abs_mertensSum_le_three_tenths {x : ℝ} (hx : 40 ≤ x) :
    |mertensSum x| ≤ 0.3 * x := by
  unfold mertensSum
  set N : ℕ := ⌊x⌋₊ with hN_def
  rw [sum_moebius_eq_odd_upper N]
  have habs_le : ∀ n : ℕ, |(μ n : ℝ)| ≤ 1 := fun n => by
    by_cases hsqf : Squarefree n
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsqf]
      push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
    · have h0 : μ n = 0 := by unfold ArithmeticFunction.moebius; simp [hsqf]
      simp [h0]
  have hcard : ((Finset.Ioc (N / 2) N).filter (fun n => n % 2 = 1)).card ≤ N / 4 + 2 := by
    have hinj : Set.InjOn (fun n : ℕ => n / 2)
        ↑((Finset.Ioc (N / 2) N).filter (fun n => n % 2 = 1)) := by
      intro a ha b hb heq
      simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
      dsimp at heq; omega
    have hmap : ((Finset.Ioc (N / 2) N).filter (fun n => n % 2 = 1)).image (fun n => n / 2) ⊆
        Finset.Icc ((N / 2) / 2) (N / 2) := by
      intro k hk
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ioc] at hk
      obtain ⟨n, ⟨⟨hn1, hn2⟩, _⟩, rfl⟩ := hk
      simp only [Finset.mem_Icc]; omega
    have hc1 := Finset.card_le_card hmap
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at hc1
    omega
  have hsum_le : |∑ n ∈ (Finset.Ioc (N / 2) N).filter (fun n => n % 2 = 1), (μ n : ℝ)| ≤
      (((Finset.Ioc (N / 2) N).filter (fun n => n % 2 = 1)).card : ℝ) := by
    calc |∑ n ∈ (Finset.Ioc (N / 2) N).filter (fun n => n % 2 = 1), (μ n : ℝ)|
        ≤ ∑ n ∈ (Finset.Ioc (N / 2) N).filter (fun n => n % 2 = 1), |(μ n : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ (Finset.Ioc (N / 2) N).filter (fun n => n % 2 = 1), (1 : ℝ) :=
          Finset.sum_le_sum fun n _ => habs_le n
      _ = _ := by simp
  have hN_le_x : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hcard_r : (((Finset.Ioc (N / 2) N).filter (fun n => n % 2 = 1)).card : ℝ) ≤
      (N : ℝ) / 4 + 2 := by
    have h1 : (((Finset.Ioc (N / 2) N).filter (fun n => n % 2 = 1)).card : ℝ) ≤
        ((N / 4 + 2 : ℕ) : ℝ) := by exact_mod_cast hcard
    have h2 : ((N / 4 : ℕ) : ℝ) ≤ (N : ℝ) / 4 := by
      have : 4 * (N / 4) ≤ N := Nat.mul_div_le N 4
      have h3 : (4 : ℝ) * ((N / 4 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
      linarith
    push_cast at h1; linarith
  linarith

end MetaMathlibExt.BalazardBordelles
