/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import MathlibExt.QuantumInformation.Finite.QuantumFourierTransform
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Totient
import Mathlib.RingTheory.RootsOfUnity.Complex
import MathlibExt.Quantum.PhaseEstimationAnalytic
import MathlibExt.Quantum.RootsFilter

/-!
# Outcome probabilities of Shor's period-finding state

The quantum step of Shor's order finding prepares the state `q ^ (-1/2) ∑_{a < q} |a⟩|f a⟩`,
where `f a` is `x ^ a` modulo `N`, applies the quantum Fourier transform `A_q` to the first
register and measures both registers. This file computes the probability of each outcome
`(c, y)` and proves Shor's lower bound on it.

* `Cslib.Shor.periodState q f` is the state `q ^ (-1/2) ∑_{a < q} |a⟩|f a⟩` on `Fin q × Y`,
  `Cslib.Shor.transformedState q f` is the state after `A_q ⊗ 1`, where `A_q` is the matrix
  `qftMatrix q`, and `Cslib.Shor.outcomeProb q f c y` is the squared modulus of its entry at
  `(c, y)`. By `Cslib.Shor.transformedState_apply` that entry is
  `(1 / q) ∑_{a < q, f a = y} exp (2 π i a c / q)`.
* If `f a = f b` exactly when `a ≡ b (mod r)`, `k < r` and `k < q`, the outcome `(c, f k)` has
  probability `‖reducedAmp q r k (r c - d q)‖ ^ 2` for every integer `d`
  (`Cslib.Shor.outcomeProb_eq_reducedAmp`), where `Cslib.Shor.reducedAmp q r k t` is
  `(1 / q) ∑_{b = 0}^{⌊(q - k - 1) / r⌋} exp (2 π i b t / q)`.
* When `r` divides `q` that outcome's probability is exact: `1 / r ^ 2` if `q / r` divides `c`,
  and `0` otherwise (`Cslib.Shor.outcomeProb_of_dvd`).
* If `2 |t| ≤ r`, then for every `ε > 0`, `r ^ 2 ‖reducedAmp q r k t‖ ^ 2 ≥ 4 / π ^ 2 - ε` once
  `q` is a large enough multiple of `r` (`Cslib.Shor.exists_le_sq_mul_norm_reducedAmp_sq`).
  For Shor's register `f a = x ^ a` in `ZMod N`, with `x` a unit of order `r` and `N ^ 2 ≤ q`,
  an outcome
  `(c, x ^ k)` with `-r/2 ≤ r c - d q ≤ r/2` for some integer `d` therefore has probability at
  least `(4 / π ^ 2 - ε) / r ^ 2` for all large `N`
  (`Cslib.Shor.exists_le_outcomeProb_of_two_mul_abs_le`), and at least `1 / (3 r ^ 2)`
  (`Cslib.Shor.exists_one_div_three_mul_sq_le_outcomeProb`).

The bounds are asymptotic, as in the source: the thresholds exist but are not given. Shor takes
`q` to be the power of `2` with `N ^ 2 ≤ q < 2 N ^ 2`; the bounds use only `N ^ 2 ≤ q`.

## Sources

* P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms on a
  quantum computer*, SIAM J. Comput. 26 (1997), 1484–1509, arXiv:quant-ph/9508027v2, Section 5:
  the states (5.1)–(5.4), the outcome probability (5.5) and its forms (5.6) and (5.7), the bound
  "asymptotically bounded below by `4/(π^2 r^2)`, and so is at least `1/3r^2` for sufficiently
  large `n`", and the conditions (5.11) and (5.12).
-/

@[expose] public section

open Matrix
open scoped Kronecker

namespace Cslib.Shor

open MathlibExt.QuantumInformation.Finite.QuantumFourierTransform

/-- **Shor's state before the Fourier transform.** For `q : ℕ` and `f : ℕ → Y`, the vector on
`Fin q × Y` whose entry at `(a, y)` is `q ^ (-1/2)` when `y = f a` and `0` otherwise: the state
`q ^ (-1/2) ∑_{a < q} |a⟩|f a⟩` of Shor's equation (5.2), where `f a` is `x ^ a` modulo `N`. -/
noncomputable def periodState {Y : Type*} [DecidableEq Y] (q : ℕ) (f : ℕ → Y) :
    Fin q × Y → ℂ :=
  fun p => if f (p.1 : ℕ) = p.2 then ((Real.sqrt q : ℝ) : ℂ)⁻¹ else 0

/-- **Shor's state after the Fourier transform.** For `q : ℕ` and `f : ℕ → Y`, the state
obtained from `periodState q f` by applying the quantum Fourier transform `A_q = qftMatrix q` to
the first register and the identity to the second, that is, the matrix `A_q ⊗ 1` (Shor's
equation (5.4)). -/
noncomputable def transformedState {Y : Type*} [Fintype Y] [DecidableEq Y] (q : ℕ)
    (f : ℕ → Y) : Fin q × Y → ℂ :=
  (qftMatrix q ⊗ₖ (1 : Matrix Y Y ℂ)) *ᵥ periodState q f

/-- **Probability of a measurement outcome.** Measuring both registers of `transformedState q f`
in the computational basis gives the outcome `(c, y)` with probability
`‖transformedState q f (c, y)‖ ^ 2`. -/
noncomputable def outcomeProb {Y : Type*} [Fintype Y] [DecidableEq Y] (q : ℕ) (f : ℕ → Y)
    (c : Fin q) (y : Y) : ℝ :=
  ‖transformedState q f (c, y)‖ ^ 2

/-- **Reduced amplitude of an outcome.** For `q r k : ℕ` and an integer `t`,
`reducedAmp q r k t = (1 / q) ∑_{b = 0}^{⌊(q - k - 1) / r⌋} exp (2 π i b t / q)`, the amplitude
inside Shor's expression (5.7) with `t` in place of `{rc}_q`. Here `q - k - 1` is natural-number
subtraction, truncated at `0`, and `/` is floor division. When `k < r` and `k < q` the terms
correspond to the `a < q` with `a ≡ k (mod r)`, through `a = b r + k`. -/
noncomputable def reducedAmp (q r k : ℕ) (t : ℤ) : ℂ :=
  (q : ℂ)⁻¹ * ∑ b ∈ Finset.range ((q - k - 1) / r + 1),
    Complex.exp (2 * Real.pi * Complex.I * b * t / q)

/-- The `a < q` with `f a = f k` are the `b r + k` with `b ≤ ⌊(q - k - 1) / r⌋`, when
`f a = f b` exactly when `a ≡ b (mod r)` (`hf`), `k < r` (`hkr`) and `k < q` (`hkq`). -/
private theorem filter_range_eq_image {Y : Type*} [DecidableEq Y] {q r : ℕ} {f : ℕ → Y}
    (hf : ∀ a b, f a = f b ↔ a ≡ b [MOD r]) {k : ℕ} (hkr : k < r) (hkq : k < q) :
    (Finset.range q).filter (fun a => f a = f k) =
      (Finset.range ((q - k - 1) / r + 1)).image (fun b => b * r + k) := by
  have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le k) hkr
  ext a
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · intro ha
    obtain ⟨haq, hfak⟩ := ha
    rw [hf a k] at hfak
    have hmod : a % r = k := by
      have h : a % r = k % r := hfak
      rwa [Nat.mod_eq_of_lt hkr] at h
    have hdecomp : a = a / r * r + k := by
      have h := Nat.div_add_mod a r
      rw [hmod, mul_comm r (a / r)] at h
      exact h.symm
    have hle : a / r ≤ (q - k - 1) / r := by
      rw [Nat.le_div_iff_mul_le hr]
      have h1 : a / r * r + k < q := by rw [← hdecomp]; exact haq
      omega
    exact ⟨a / r, Nat.lt_succ_iff.mpr hle, hdecomp.symm⟩
  · intro hb
    obtain ⟨b, hbmem, hbeq⟩ := hb
    have hb2 : b * r ≤ q - k - 1 :=
      (Nat.le_div_iff_mul_le hr).mp (Nat.le_of_lt_succ hbmem)
    have hlt : b * r + k < q := by omega
    have hmodeq : b * r + k ≡ k [MOD r] := by
      change (b * r + k) % r = k % r
      rw [add_comm (b * r) k, mul_comm b r, Nat.add_mul_mod_self_left]
    rw [← hbeq]
    exact ⟨hlt, (hf _ _).mpr hmodeq⟩

/-- **Amplitudes after the Fourier transform.** For `q : ℕ`, `f : ℕ → Y`, `c : Fin q` and
`y : Y`, the entry of `transformedState q f` at `(c, y)` is
`(1 / q) ∑_{a < q, f a = y} exp (2 π i a c / q)` (Shor's equations (5.4) and (5.5)). -/
theorem transformedState_apply {Y : Type*} [Fintype Y] [DecidableEq Y] (q : ℕ) (f : ℕ → Y)
    (c : Fin q) (y : Y) :
    transformedState q f (c, y) =
      (q : ℂ)⁻¹ * ∑ a ∈ (Finset.range q).filter (fun a => f a = y),
        Complex.exp (2 * Real.pi * Complex.I * a * (c : ℕ) / q) := by
  have hsqrt : ((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ) = (q : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg q),
      Complex.ofReal_natCast]
  have hss : ((Real.sqrt q : ℝ) : ℂ)⁻¹ * ((Real.sqrt q : ℝ) : ℂ)⁻¹ = (q : ℂ)⁻¹ := by
    rw [← mul_inv, hsqrt]
  have hssE : ∀ E : ℂ, ((Real.sqrt q : ℝ) : ℂ)⁻¹ * E * ((Real.sqrt q : ℝ) : ℂ)⁻¹ =
      (q : ℂ)⁻¹ * E := by
    intro
    rw [← hss]
    ring
  have hperx : ∀ x : Fin q,
      (∑ y_1 : Y, ((Real.sqrt q : ℝ) : ℂ)⁻¹ *
        Complex.exp (2 * Real.pi * Complex.I * c * x / q) * (1 : Matrix Y Y ℂ) y y_1 *
        (if f ↑x = y_1 then ((Real.sqrt q : ℝ) : ℂ)⁻¹ else 0)) =
      (if f ↑x = y then (q : ℂ)⁻¹ *
        Complex.exp (2 * Real.pi * Complex.I * x * c / q) else 0) := by
    intro x
    have h₀ : ∀ y_1 ∈ (Finset.univ : Finset Y), y_1 ≠ y →
        ((Real.sqrt q : ℝ) : ℂ)⁻¹ *
        Complex.exp (2 * Real.pi * Complex.I * c * x / q) * (1 : Matrix Y Y ℂ) y y_1 *
        (if f ↑x = y_1 then ((Real.sqrt q : ℝ) : ℂ)⁻¹ else 0) = 0 := by
      intro y_1 _ hne
      rw [Matrix.one_apply_ne (Ne.symm hne), mul_zero, zero_mul]
    have h₁ : y ∉ (Finset.univ : Finset Y) →
        ((Real.sqrt q : ℝ) : ℂ)⁻¹ *
        Complex.exp (2 * Real.pi * Complex.I * c * x / q) * (1 : Matrix Y Y ℂ) y y *
        (if f ↑x = y then ((Real.sqrt q : ℝ) : ℂ)⁻¹ else 0) = 0 :=
      fun h => absurd (Finset.mem_univ y) h
    simp only [Finset.sum_eq_single y h₀ h₁, Matrix.one_apply_eq]
    by_cases h : f ↑x = y
    · simp only [h, ite_true, mul_one]
      have harg : (2 * Real.pi * Complex.I * c * x / q : ℂ) =
          (2 * Real.pi * Complex.I * x * c / q : ℂ) := by ring
      rw [hssE, harg]
    · simp only [h, ite_false, mul_one, mul_zero]
  simp only [transformedState, periodState, Matrix.mulVec_apply_eq_sum,
    Fintype.sum_prod_type, Matrix.kronecker_apply, qftMatrix_apply, hperx]
  have hconv : (∑ x : Fin q, (if f ↑x = y then (q : ℂ)⁻¹ *
      Complex.exp (2 * Real.pi * Complex.I * x * c / q) else 0)) =
      ∑ n ∈ Finset.range q, (if f n = y then (q : ℂ)⁻¹ *
        Complex.exp (2 * Real.pi * Complex.I * n * c / q) else 0) :=
    Fin.sum_univ_eq_sum_range (fun n : ℕ => (if f n = y then (q : ℂ)⁻¹ *
      Complex.exp (2 * Real.pi * Complex.I * n * c / q) else 0)) q
  rw [hconv, Finset.mul_sum, Finset.sum_filter]

/-- **Outcome probabilities of a periodic register.** Let `f : ℕ → Y` satisfy `f a = f b` exactly
when `a ≡ b (mod r)` (`hf`), and let `k < r` (`hkr`) and `k < q` (`hkq`). Then for every
`c : Fin q` and every integer `d`, the outcome `(c, f k)` has probability
`‖reducedAmp q r k (r c - d q)‖ ^ 2`: the sum over the `a ≡ k (mod r)` is reindexed by
`a = b r + k`, the factor `exp (2 π i k c / q)` has modulus `1`, and `exp (2 π i b d) = 1`
(Shor's equations (5.6) and (5.7)). -/
theorem outcomeProb_eq_reducedAmp {Y : Type*} [Fintype Y] [DecidableEq Y] {q r : ℕ}
    {f : ℕ → Y} (hf : ∀ a b, f a = f b ↔ a ≡ b [MOD r]) {k : ℕ} (hkr : k < r) (hkq : k < q)
    (c : Fin q) (d : ℤ) :
    outcomeProb q f c (f k) = ‖reducedAmp q r k (r * (c : ℕ) - d * q)‖ ^ 2 := by
  have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le k) hkr
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinj : Set.InjOn (fun b => b * r + k)
      ↑(Finset.range ((q - k - 1) / r + 1)) := by
    intro b _ b' _ h
    change b * r + k = b' * r + k at h
    have h2 : b * r = b' * r := Nat.add_right_cancel h
    exact Nat.mul_right_cancel hr h2
  have hexp : ∀ b : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * ((b * r + k : ℕ) : ℂ) * c / q) =
      Complex.exp (2 * Real.pi * Complex.I * k * c / q) *
      Complex.exp (2 * Real.pi * Complex.I * b * ((r * (c:ℕ) - d * q : ℤ) : ℂ) / q) := by
    intro b
    have harg : (2 * Real.pi * Complex.I * ((b * r + k : ℕ) : ℂ) * c / q : ℂ) =
        ((2 * Real.pi * Complex.I * k * c / q +
          2 * Real.pi * Complex.I * b * ((r * (c:ℕ) - d * q : ℤ) : ℂ) / q) +
          (((b : ℤ) * d : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
      push_cast
      field_simp
      ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
      ← Complex.exp_add]
  have hsum : (∑ b ∈ Finset.range ((q - k - 1) / r + 1),
      Complex.exp (2 * Real.pi * Complex.I * ((b * r + k : ℕ) : ℂ) * c / q)) =
      Complex.exp (2 * Real.pi * Complex.I * k * c / q) *
      (∑ b ∈ Finset.range ((q - k - 1) / r + 1),
        Complex.exp (2 * Real.pi * Complex.I * b * ((r * (c:ℕ) - d * q : ℤ) : ℂ) / q)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    exact hexp b
  have hE0arg : (2 * Real.pi * Complex.I * k * c / q : ℂ) =
      (((2 * Real.pi * k * (c:ℕ) / q : ℝ)) : ℂ) * Complex.I := by
    push_cast
    ring
  have hE0 : Complex.exp (2 * Real.pi * Complex.I * k * c / q) =
      Complex.exp ((((2 * Real.pi * k * (c:ℕ) / q : ℝ))) * Complex.I) := by
    rw [hE0arg]
  have hE0norm : ‖Complex.exp (2 * Real.pi * Complex.I * k * c / q)‖ = 1 := by
    rw [hE0, Complex.norm_exp_ofReal_mul_I]
  have hring : ∀ X : ℂ, (q : ℂ)⁻¹ * (Complex.exp (2 * Real.pi * Complex.I * k * c / q) * X) =
      Complex.exp (2 * Real.pi * Complex.I * k * c / q) * ((q : ℂ)⁻¹ * X) :=
    fun _ => by ring
  simp only [outcomeProb, transformedState_apply, filter_range_eq_image hf hkr hkq,
    reducedAmp, Finset.sum_image hinj]
  rw [hsum, hring, norm_mul, hE0norm, one_mul]

/-- **Exact outcome probabilities when the period divides `q`.** Let `f : ℕ → Y` satisfy
`f a = f b` exactly when `a ≡ b (mod r)` (`hf`), let `r` divide `q` (`hrq`) and let `k < r`
(`hkr`). Then for every `c : Fin q` the outcome `(c, f k)` has probability `1 / r ^ 2` if `q / r`
divides `c`, and `0` otherwise. Here `q / r` is the natural-number quotient, exact since `r` divides
`q`. -/
theorem outcomeProb_of_dvd {Y : Type*} [Fintype Y] [DecidableEq Y] {q r : ℕ} {f : ℕ → Y}
    (hf : ∀ a b, f a = f b ↔ a ≡ b [MOD r]) (hrq : r ∣ q) {k : ℕ} (hkr : k < r)
    (c : Fin q) :
    outcomeProb q f c (f k) = if q / r ∣ (c : ℕ) then 1 / (r : ℝ) ^ 2 else 0 := by
  have hr_pos : 0 < r := by omega
  have hq_pos : 0 < q := by
    have h := c.isLt
    omega
  obtain ⟨s, hs⟩ := hrq
  have hs_pos : 0 < s := by
    rcases Nat.eq_zero_or_pos s with rfl | h
    · simp at hs
      omega
    · exact h
  have hs1 : 1 ≤ s := hs_pos
  have hle : r ≤ q := by
    calc r = r * 1 := (Nat.mul_one r).symm
      _ ≤ r * s := Nat.mul_le_mul_left r hs1
      _ = q := hs.symm
  have hkq : k < q := lt_of_lt_of_le hkr hle
  have hmain := outcomeProb_eq_reducedAmp hf hkr hkq c (0 : ℤ)
  simp only [zero_mul, sub_zero] at hmain
  have hs_eq : s = (s - 1) + 1 := (Nat.sub_add_cancel hs1).symm
  have hmul : r * s = r * (s - 1) + r := by
    conv_lhs => rw [hs_eq]
    rw [Nat.mul_add, Nat.mul_one]
  have hk_le : k + 1 ≤ r := hkr
  have hsub : r * s - k - 1 = (r - k - 1) + r * (s - 1) := by
    rw [hmul]
    omega
  have hlt : r - k - 1 < r := by omega
  have hdiv0 : (r - k - 1) / r = 0 := Nat.div_eq_of_lt hlt
  have hdiv : ((r - k - 1) + r * (s - 1)) / r = (s - 1) := by
    rw [Nat.add_mul_div_left _ _ hr_pos, hdiv0, Nat.zero_add]
  have hcount : (q - k - 1) / r + 1 = s := by
    rw [hs, hsub, hdiv]
    omega
  have hqr : q / r = s := by
    rw [hs, Nat.mul_div_cancel_left _ hr_pos]
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hr_neC : (r : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hr_pos
  have hs_neC : (s : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hs_pos
  have hqC : (q : ℂ) = (r : ℂ) * (s : ℂ) := by
    rw [hs]
    push_cast
    ring
  have htC : ((↑r * ↑(c : ℕ) : ℤ) : ℂ) = (r : ℂ) * ((c : ℕ) : ℂ) := by
    push_cast
    ring
  have hprim : IsPrimitiveRoot
      (Complex.exp (2 * Real.pi * Complex.I / (s : ℂ))) s :=
    Complex.isPrimitiveRoot_exp s hs_ne
  have hpow : (Complex.exp (2 * Real.pi * Complex.I / (s : ℂ))) ^ s = 1 :=
    hprim.pow_eq_one
  have hsum := MathlibExt.Quantum.RootsFilter.roots_filter
    (Complex.exp (2 * Real.pi * Complex.I / (s : ℂ))) hs_pos hpow (c : ℕ)
  have hiff : (Complex.exp (2 * Real.pi * Complex.I / (s : ℂ))) ^ (c : ℕ) = 1 ↔
      s ∣ (c : ℕ) :=
    hprim.pow_eq_one_iff_dvd (c : ℕ)
  have hsum_eq : (∑ b ∈ Finset.range ((q - k - 1) / r + 1),
      Complex.exp (2 * Real.pi * Complex.I * b * (↑r * ↑(c : ℕ) : ℤ) / q))
      = (if s ∣ (c : ℕ) then (s : ℂ) else 0) := by
    rw [hcount]
    have hcongr : (∑ b ∈ Finset.range s,
        Complex.exp (2 * Real.pi * Complex.I * b * (↑r * ↑(c : ℕ) : ℤ) / q))
        = (∑ b ∈ Finset.range s,
          ((Complex.exp (2 * Real.pi * Complex.I / (s : ℂ)) ^ (c : ℕ)) ^ b)) := by
      apply Finset.sum_congr rfl
      intro b _
      have harg : (2 * Real.pi * Complex.I * b * (↑r * ↑(c : ℕ) : ℤ) / q : ℂ)
          = (b : ℂ) * (((c : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (s : ℂ))) := by
        rw [htC, hqC]
        field_simp
      rw [harg, Complex.exp_nat_mul, Complex.exp_nat_mul]
    rw [hcongr, hsum]
    by_cases h : s ∣ (c : ℕ)
    · have h1 : (Complex.exp (2 * Real.pi * Complex.I / (s : ℂ))) ^ (c : ℕ) = 1 :=
        hiff.mpr h
      simp [h, h1]
    · have h1 : ¬ (Complex.exp (2 * Real.pi * Complex.I / (s : ℂ))) ^ (c : ℕ) = 1 := by
        intro hh
        exact h (hiff.mp hh)
      simp [h, h1]
  rw [hmain, hqr]
  unfold reducedAmp
  rw [hsum_eq]
  by_cases h : s ∣ (c : ℕ)
  · have h1 : (if s ∣ (c : ℕ) then (s : ℂ) else 0) = (s : ℂ) := by simp [h]
    rw [h1]
    have hval : ((q : ℂ)⁻¹ * (s : ℂ)) = ((r : ℂ)⁻¹ : ℂ) := by
      rw [hqC]
      field_simp
    rw [hval, norm_inv, Complex.norm_natCast]
    simp [h]
  · have h1 : (if s ∣ (c : ℕ) then (s : ℂ) else 0) = 0 := by simp [h]
    rw [h1]
    simp [h]

/-- A lower bound with explicit error: if `2 r ≤ q` (`h2r`), `k < r` (`hkr`) and `2 |t| ≤ r`
(`ht`), then `2 / π - (4 / π + 1) (r / q) ≤ r ‖reducedAmp q r k t‖`. -/
private theorem le_mul_norm_reducedAmp {q r k : ℕ} {t : ℤ} (h2r : 2 * r ≤ q) (hkr : k < r)
    (ht : 2 * |t| ≤ r) :
    2 / Real.pi - (4 / Real.pi + 1) * ((r : ℝ) / q) ≤ (r : ℝ) * ‖reducedAmp q r k t‖ := by
  set m : ℕ := (q - k - 1) / r with hm
  have hr : 0 < r := by omega
  have hqN : 0 < q := by omega
  have hm1 : 0 < m := by
    rw [hm]
    exact Nat.div_pos (by omega) hr
  have hmrN : m * r ≤ q := by
    have h1 := Nat.div_mul_le_self (q - k - 1) r
    have h2 : q - k - 1 ≤ q := by omega
    have h3 := le_trans h1 h2
    rwa [← hm] at h3
  have hcountN : q - 2 * r ≤ m * r := by
    have hdiv := Nat.div_add_mod (q - k - 1) r
    rw [← hm, mul_comm r m] at hdiv
    have hmod := Nat.mod_lt (q - k - 1) hr
    omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqN
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hm2 : (0 : ℝ) < 2 * (m : ℝ) := by linarith [hmR]
  have hq0 : (q : ℝ) ≠ 0 := ne_of_gt hqR
  have hmC0 : (m : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hm1
  have hmrR : (m : ℝ) * (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hmrN
  have hcountR : (q : ℝ) - 2 * (r : ℝ) ≤ (m : ℝ) * (r : ℝ) := by
    have h : ((q - 2 * r : ℕ) : ℝ) ≤ ((m * r : ℕ) : ℝ) := by exact_mod_cast hcountN
    rw [Nat.cast_sub h2r] at h
    push_cast at h
    linarith [h]
  have htR : 2 * |(t : ℝ)| ≤ (r : ℝ) := by exact_mod_cast ht
  have hδ : |(t : ℝ) / (q : ℝ)| ≤ 1 / (2 * (m : ℝ)) := by
    rw [abs_div, abs_of_pos hqR, div_le_iff₀ hqR, div_mul_eq_mul_div, one_mul,
      le_div_iff₀ hm2]
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    have hmul : (2 * |(t : ℝ)|) * (m : ℝ) ≤ (r : ℝ) * (m : ℝ) :=
      mul_le_mul_of_nonneg_right htR hm0
    linarith [hmul, hmrR]
  have hsplit :
      (∑ b ∈ Finset.range (m + 1), Complex.exp (2 * Real.pi * Complex.I * b * t / q))
        = (∑ b ∈ Finset.range m, Complex.exp (2 * Real.pi * Complex.I * b * t / q))
          + Complex.exp (2 * Real.pi * Complex.I * m * t / q) :=
    Finset.sum_range_succ _ _
  have hpe : ((m : ℂ)
      * MathlibExt.Quantum.PhaseEstimationAnalytic.peAmp m ((t : ℝ) / (q : ℝ)))
      = ∑ b ∈ Finset.range m, Complex.exp (2 * Real.pi * Complex.I * b * t / q) := by
    unfold MathlibExt.Quantum.PhaseEstimationAnalytic.peAmp
    rw [← mul_assoc, mul_one_div_cancel hmC0, one_mul]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    congr 1
    rw [Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_natCast]
    ring
  have hnorm_e : ‖Complex.exp (2 * Real.pi * Complex.I * m * t / q)‖ = 1 := by
    have harg : (2 * Real.pi * Complex.I * m * t / q)
        = ((((2 * Real.pi * (m : ℝ) * (t : ℝ) / (q : ℝ)) : ℝ)) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg]
    exact Complex.norm_exp_ofReal_mul_I _
  have hpe_lo : 2 / Real.pi
      ≤ ‖MathlibExt.Quantum.PhaseEstimationAnalytic.peAmp m ((t : ℝ) / (q : ℝ))‖ := by
    have h := MathlibExt.Quantum.PhaseEstimationAnalytic.four_div_pi_sq_le_normSq_peAmp
      m hm1 ((t : ℝ) / (q : ℝ)) hδ
    have heq : (2 / Real.pi) ^ 2 = 4 / Real.pi ^ 2 := by rw [div_pow]; norm_num
    have h2 : (2 / Real.pi) ^ 2
        ≤ ‖MathlibExt.Quantum.PhaseEstimationAnalytic.peAmp m ((t : ℝ) / (q : ℝ))‖ ^ 2 := by
      rwa [heq]
    have h3 := abs_le_of_sq_le_sq h2 (norm_nonneg _)
    rwa [abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi)] at h3
  have hS' : (m : ℝ) * (2 / Real.pi)
      ≤ ‖∑ b ∈ Finset.range m, Complex.exp (2 * Real.pi * Complex.I * b * t / q)‖ := by
    rw [← hpe, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hpe_lo (Nat.cast_nonneg _)
  have hS : (m : ℝ) * (2 / Real.pi) - 1
      ≤ ‖∑ b ∈ Finset.range (m + 1), Complex.exp (2 * Real.pi * Complex.I * b * t / q)‖ := by
    have h := norm_sub_norm_le
      (∑ b ∈ Finset.range m, Complex.exp (2 * Real.pi * Complex.I * b * t / q))
      (-Complex.exp (2 * Real.pi * Complex.I * m * t / q))
    rw [norm_neg, hnorm_e, sub_neg_eq_add, ← hsplit] at h
    linarith [h, hS']
  have hA : ‖reducedAmp q r k t‖ = (q : ℝ)⁻¹
      * ‖∑ b ∈ Finset.range (m + 1), Complex.exp (2 * Real.pi * Complex.I * b * t / q)‖ := by
    have hdef : reducedAmp q r k t = (q : ℂ)⁻¹
        * ∑ b ∈ Finset.range (m + 1), Complex.exp (2 * Real.pi * Complex.I * b * t / q) := by
      simp only [reducedAmp, ← hm]
    rw [hdef, norm_mul, norm_inv, Complex.norm_natCast]
  have hfrac : 1 - 2 * ((r : ℝ) / (q : ℝ)) ≤ ((m : ℝ) * (r : ℝ)) / (q : ℝ) := by
    rw [le_div_iff₀ hqR]
    have heq : (1 - 2 * ((r : ℝ) / (q : ℝ))) * (q : ℝ) = (q : ℝ) - 2 * (r : ℝ) := by
      rw [sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hq0]
    rw [heq]
    exact hcountR
  have hpi0 : (0 : ℝ) ≤ 2 / Real.pi := by positivity
  have hrq0 : (0 : ℝ) ≤ (r : ℝ) / (q : ℝ) := div_nonneg (Nat.cast_nonneg _) hqR.le
  calc 2 / Real.pi - (4 / Real.pi + 1) * ((r : ℝ) / (q : ℝ))
      = (2 / Real.pi) * (1 - 2 * ((r : ℝ) / (q : ℝ))) - (r : ℝ) / (q : ℝ) := by ring
    _ ≤ (2 / Real.pi) * (((m : ℝ) * (r : ℝ)) / (q : ℝ)) - (r : ℝ) / (q : ℝ) :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left hfrac hpi0) _
    _ = ((r : ℝ) / (q : ℝ)) * ((2 / Real.pi) * (m : ℝ) - 1) := by ring
    _ ≤ ((r : ℝ) / (q : ℝ))
          * ‖∑ b ∈ Finset.range (m + 1),
            Complex.exp (2 * Real.pi * Complex.I * b * t / q)‖ :=
        mul_le_mul_of_nonneg_left (by linarith [hS]) hrq0
    _ = (r : ℝ) * ‖reducedAmp q r k t‖ := by rw [hA, div_eq_mul_inv]; ring

/-- **Shor's per-state bound, asymptotic form.** For every `ε > 0` (`hε`) there is `M : ℕ` such
that for all `q r k : ℕ` and every integer `t` with `M r ≤ q`, `k < r` and `2 |t| ≤ r`,
`4 / π ^ 2 - ε ≤ r ^ 2 ‖reducedAmp q r k t‖ ^ 2`. With `t = r c - d q`, via
`outcomeProb_eq_reducedAmp` for a register of exact period `r`, this bounds the probability
of an outcome satisfying Shor's condition (5.12) below by
`4 / (π ^ 2 r ^ 2) - ε / r ^ 2`; `M` is not given explicitly. -/
theorem exists_le_sq_mul_norm_reducedAmp_sq {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ q r k : ℕ, ∀ t : ℤ, M * r ≤ q → k < r → 2 * |t| ≤ r →
      4 / Real.pi ^ 2 - ε ≤ (r : ℝ) ^ 2 * ‖reducedAmp q r k t‖ ^ 2 := by
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge ((4 / Real.pi) * ((4 / Real.pi) + 1) / ε)
  refine ⟨max M₀ 2, fun q r k t hMq hkr ht => ?_⟩
  rcases eq_zero_or_pos r with rfl | hrpos
  · exact absurd hkr (Nat.not_lt_zero k)
  have hM2 : (2 : ℕ) ≤ max M₀ 2 := le_max_right _ _
  have hM0 : (4 / Real.pi) * ((4 / Real.pi) + 1) / ε ≤ ((max M₀ 2 : ℕ) : ℝ) :=
    le_trans hM₀ (by exact_mod_cast le_max_left _ _)
  have h2r : 2 * r ≤ q := le_trans (Nat.mul_le_mul hM2 (le_refl r)) hMq
  have hpriv := le_mul_norm_reducedAmp h2r hkr ht
  set x : ℝ := ((4 / Real.pi) + 1) * ((r : ℝ) / (q : ℝ)) with hxdef
  have hqN : 0 < q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqN
  have hMN : 0 < max M₀ 2 := by omega
  have hMR : (0 : ℝ) < ((max M₀ 2 : ℕ) : ℝ) := by exact_mod_cast hMN
  have hrq : (r : ℝ) / (q : ℝ) ≤ 1 / ((max M₀ 2 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hqR, div_mul_eq_mul_div, one_mul, le_div_iff₀ hMR]
    have hcast : ((max M₀ 2 : ℕ) : ℝ) * (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hMq
    linarith [hcast]
  have hCM : (4 / Real.pi) * ((4 / Real.pi) + 1) / ((max M₀ 2 : ℕ) : ℝ) ≤ ε := by
    rw [div_le_iff₀ hMR]
    have h2 := hM0
    rw [div_le_iff₀ hε] at h2
    linarith [h2]
  have hCx : (4 / Real.pi) * x ≤ ε := by
    have hC0 : (0 : ℝ) ≤ (4 / Real.pi) * ((4 / Real.pi) + 1) := by positivity
    have h3 : ((4 / Real.pi) * ((4 / Real.pi) + 1)) * ((r : ℝ) / (q : ℝ))
        ≤ ((4 / Real.pi) * ((4 / Real.pi) + 1)) * (1 / ((max M₀ 2 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hrq hC0
    have heq1 : (4 / Real.pi) * x
        = ((4 / Real.pi) * ((4 / Real.pi) + 1)) * ((r : ℝ) / (q : ℝ)) := by
      rw [hxdef]; ring
    have heq2 : ((4 / Real.pi) * ((4 / Real.pi) + 1)) * (1 / ((max M₀ 2 : ℕ) : ℝ))
        = (4 / Real.pi) * ((4 / Real.pi) + 1) / ((max M₀ 2 : ℕ) : ℝ) := by ring
    have h4 : ((4 / Real.pi) * ((4 / Real.pi) + 1)) * ((r : ℝ) / (q : ℝ))
        ≤ (4 / Real.pi) * ((4 / Real.pi) + 1) / ((max M₀ 2 : ℕ) : ℝ) := by
      rw [← heq2]
      exact h3
    rw [heq1]
    exact le_trans h4 hCM
  by_cases hx : x ≤ 2 / Real.pi
  · have hnn : (0 : ℝ) ≤ 2 / Real.pi - x := by linarith [hx]
    have hsq : (2 / Real.pi - x) ^ 2 ≤ ((r : ℝ) * ‖reducedAmp q r k t‖) ^ 2 :=
      pow_le_pow_left₀ hnn hpriv 2
    have hsq2 : ((r : ℝ) * ‖reducedAmp q r k t‖) ^ 2
        = (r : ℝ) ^ 2 * ‖reducedAmp q r k t‖ ^ 2 := by ring
    rw [hsq2] at hsq
    have hlow : 4 / Real.pi ^ 2 - ε ≤ (2 / Real.pi - x) ^ 2 := by
      have hx2 : (0 : ℝ) ≤ x ^ 2 := sq_nonneg _
      have hexp : (2 / Real.pi - x) ^ 2 = 4 / Real.pi ^ 2 - (4 / Real.pi) * x + x ^ 2 := by
        have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        field_simp
        ring
      rw [hexp]
      linarith [hCx, hx2]
    exact le_trans hlow hsq
  · simp only [not_le] at hx
    have h1 : (4 / Real.pi) * (2 / Real.pi) < (4 / Real.pi) * x :=
      mul_lt_mul_of_pos_left hx (by positivity)
    have heq : (4 / Real.pi) * (2 / Real.pi) = 2 * (4 / Real.pi ^ 2) := by
      rw [div_mul_div_comm, ← pow_two]
      ring
    have hpos : (0 : ℝ) < 4 / Real.pi ^ 2 := by positivity
    have hbig : 4 / Real.pi ^ 2 ≤ ε := by linarith [hCx, h1, heq, hpos]
    have hnonneg : (0 : ℝ) ≤ (r : ℝ) ^ 2 * ‖reducedAmp q r k t‖ ^ 2 := by positivity
    linarith [hbig, hnonneg]

/-- Shor's register `a ↦ x ^ a` in `ZMod N` repeats exactly with period `orderOf x`. -/
private theorem coe_pow_eq_coe_pow_iff {N : ℕ} (x : (ZMod N)ˣ) (a b : ℕ) :
    (x : ZMod N) ^ a = (x : ZMod N) ^ b ↔ a ≡ b [MOD orderOf x] := by
  rw [←Units.val_pow_eq_pow_val, ←Units.val_pow_eq_pow_val, Units.val_inj]
  exact pow_eq_pow_iff_modEq

/-- **Units have order less than the modulus.** For `1 < N` (`hN`), every unit of `ZMod N` has
order less than `N`, since its order is at most `φ(N) < N`. -/
theorem orderOf_units_lt {N : ℕ} (hN : 1 < N) (x : (ZMod N)ˣ) : orderOf x < N := by
  have : NeZero N := ⟨by omega⟩
  calc orderOf x ≤ Fintype.card (ZMod N)ˣ := orderOf_le_card_univ
    _ = N.totient := ZMod.card_units_eq_totient N
    _ < N := Nat.totient_lt N hN

/-- **Shor's per-state bound for order finding.** For every `ε > 0` (`hε`) there is `N₀ : ℕ` such
that the following holds for every `N ≥ N₀` (with `NeZero N`, so that `ZMod N` is finite), every
unit `x` of `ZMod N` with order `r = orderOf x`, every `q` with `N ^ 2 ≤ q`, every `c : Fin q`,
every `k < r` and every integer `d` with `2 |r c - d q| ≤ r` in `ℤ`, that is
`-r/2 ≤ r c - d q ≤ r/2` (Shor's (5.12)): in Shor's state with second register `x ^ a` in
`ZMod N`, the outcome `(c, x ^ k)` has probability at least `(4 / π ^ 2 - ε) / r ^ 2`. This is
Shor's "asymptotically bounded below by `4/(π^2 r^2)`"; `N₀` is not given explicitly. -/
theorem exists_le_outcomeProb_of_two_mul_abs_le {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ (x : (ZMod N)ˣ) (q : ℕ) (c : Fin q) (k : ℕ)
      (d : ℤ), N ^ 2 ≤ q → k < orderOf x →
      2 * |(orderOf x : ℤ) * (c : ℕ) - d * q| ≤ (orderOf x : ℤ) →
      (4 / Real.pi ^ 2 - ε) / (orderOf x : ℝ) ^ 2 ≤
        outcomeProb q (fun a => (x : ZMod N) ^ a) c ((x : ZMod N) ^ k) := by
  obtain ⟨M, hM⟩ := exists_le_sq_mul_norm_reducedAmp_sq hε
  refine ⟨max M 2, fun N _ hN0 x q c k d hq hk htd => ?_⟩
  have hMle : M ≤ N := le_trans (Nat.le_max_left M 2) hN0
  have h2le : 2 ≤ N := le_trans (Nat.le_max_right M 2) hN0
  have h1lt : 1 < N := by omega
  have hrlt : orderOf x < N := orderOf_units_lt h1lt x
  have hNle : N ≤ N ^ 2 := by
    calc N = N * 1 := (Nat.mul_one N).symm
      _ ≤ N * N := Nat.mul_le_mul le_rfl (by omega : 1 ≤ N)
      _ = N ^ 2 := (pow_two N).symm
  have hNq : N ≤ q := le_trans hNle hq
  have hkq : k < q := lt_of_lt_of_le (lt_trans hk hrlt) hNq
  have hMrq : M * orderOf x ≤ q := by
    calc M * orderOf x ≤ N * N := Nat.mul_le_mul hMle (le_of_lt hrlt)
      _ = N ^ 2 := (pow_two N).symm
      _ ≤ q := hq
  have hf : ∀ a b, (fun a => (x : ZMod N) ^ a) a = (fun a => (x : ZMod N) ^ a) b ↔
      a ≡ b [MOD orderOf x] := fun a b => coe_pow_eq_coe_pow_iff x a b
  have hProb := outcomeProb_eq_reducedAmp hf hk hkq c d
  have hBound := hM q (orderOf x) k _ hMrq hk htd
  have hrpos : (0 : ℝ) < (orderOf x : ℝ) := by
    have hpos : 0 < orderOf x := lt_of_le_of_lt (Nat.zero_le k) hk
    exact Nat.cast_pos.mpr hpos
  have hrSqPos : (0 : ℝ) < (orderOf x : ℝ) ^ 2 := pow_pos hrpos 2
  rw [hProb, div_le_iff₀ hrSqPos, mul_comm]
  exact hBound

/-- **Shor's `1 / (3 r ^ 2)` bound.** There is `N₀ : ℕ` such that for every `N ≥ N₀` (with
`NeZero N`), every unit `x` of `ZMod N` with order `r = orderOf x`, every `q` with `N ^ 2 ≤ q`,
every `c : Fin q`, every `k < r` and every integer `d` with `2 |r c - d q| ≤ r` in `ℤ` (Shor's
(5.12)), the outcome `(c, x ^ k)` of Shor's state with second register `x ^ a` in `ZMod N` has
probability at least `1 / (3 r ^ 2)`. `N₀` is not given explicitly. -/
theorem exists_one_div_three_mul_sq_le_outcomeProb :
    ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ (x : (ZMod N)ˣ) (q : ℕ) (c : Fin q) (k : ℕ)
      (d : ℤ), N ^ 2 ≤ q → k < orderOf x →
      2 * |(orderOf x : ℤ) * (c : ℕ) - d * q| ≤ (orderOf x : ℤ) →
      1 / (3 * (orderOf x : ℝ) ^ 2) ≤
        outcomeProb q (fun a => (x : ZMod N) ^ a) c ((x : ZMod N) ^ k) := by
  have hpos : (0 : ℝ) < Real.pi ^ 2 := pow_pos Real.pi_pos 2
  have hpi2 : Real.pi ^ 2 < 12 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hlt : (1 : ℝ) / 3 < 4 / Real.pi ^ 2 := by
    rw [div_lt_div_iff₀ (by norm_num) hpos]
    nlinarith [hpi2]
  have hε : (0 : ℝ) < 4 / Real.pi ^ 2 - 1 / 3 := sub_pos.mpr hlt
  obtain ⟨N₀, hN₀⟩ := exists_le_outcomeProb_of_two_mul_abs_le hε
  refine ⟨N₀, fun N _ hN x q c k d hq hk htd => ?_⟩
  have h := hN₀ N hN x q c k d hq hk htd
  have hordpos : 0 < orderOf x := lt_of_le_of_lt (Nat.zero_le k) hk
  have hrpos : (0 : ℝ) < (orderOf x : ℝ) := Nat.cast_pos.mpr hordpos
  have hrNe : (orderOf x : ℝ) ≠ 0 := ne_of_gt hrpos
  have hEq : (1 : ℝ) / (3 * (orderOf x : ℝ) ^ 2) =
      (4 / Real.pi ^ 2 - (4 / Real.pi ^ 2 - 1 / 3)) / (orderOf x : ℝ) ^ 2 := by
    rw [sub_sub_cancel]
    field_simp
  rwa [hEq]

end Cslib.Shor
