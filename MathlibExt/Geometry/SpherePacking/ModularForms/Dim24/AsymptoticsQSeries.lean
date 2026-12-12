/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`SpherePacking/ModularForms/FG/Positivity.lean`
(Sphere-Packing-Lean, https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean, at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef):
Copyright (c) the Sphere-Packing-Lean contributors; the source file carries no copyright line
or author list of its own.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

`SpherePacking/ModularForms/Eisenstein.lean`
(Sphere-Packing-Lean, https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean, at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef):
Copyright (c) the Sphere-Packing-Lean contributors; the source file carries no copyright line
or author list of its own.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Changes made: ported to Lean 4.36 and Mathlib v4.36.0, moved into the `MathlibExt` namespace,
and adapted the statements and proofs to this file and to the current Mathlib API.
-/

module

public import MathlibExt.NumberTheory.ModularForms.ImaginaryAxis.Restriction
public import MathlibExt.NumberTheory.ModularForms.Quasimodular.E2
public import MathlibExt.NumberTheory.ModularForms.Quasimodular.Eisenstein
public import MathlibExt.NumberTheory.ModularForms.SerreDerivative.Basic
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.Topology.Order.Compact
import MathlibExt.NumberTheory.ModularForms.QSeries.ExpImagAxis
import MathlibExt.NumberTheory.ModularForms.QSeries.SummableExp
import MathlibExt.NumberTheory.ModularForms.QSeries.SummablePNat
import MathlibExt.NumberTheory.ModularForms.ThetaConstants.QExpansion

/-!
# `q`-series with polynomially bounded coefficients

For `a : ℕ → ℂ` we write `qSeries a z = ∑ₙ aₙ qⁿ` with `q = exp(2πiz)`. When the coefficients are
bounded by a polynomial in `n`, the series converges on `ℍ`, tends to `a₀` at `i∞`, can be
differentiated termwise (`D qⁿ = n qⁿ`), and is positive on the imaginary axis when its
coefficients are nonnegative reals and not all zero.

We record the `q`-expansions `E₂ = 1 - 24 ∑ σ₁(n) qⁿ`, `E₄ = 1 + 240 ∑ σ₃(n) qⁿ` and
`E₆ = 1 - 504 ∑ σ₅(n) qⁿ`, and the series `∑ n σₖ(n) qⁿ` that appear as the extremal
quasimodular forms `X₄,₂ = -D E₂ / 24`, `X₆,₁ = D E₄ / 240`, `X₈,₁ = -D E₆ / 504` of
[Lee, Lemma 4.1].

## Main definitions

* `qSeries a`: the function `z ↦ ∑ₙ aₙ exp(2πinz)` on `ℍ`.
* `IsPolyBounded a`: `‖aₙ‖ ≤ C (n + 1)ᵏ` for some `C` and `k`.
* `e₂Coeff`, `e₄Coeff`, `e₆Coeff`: the `q`-coefficients of `E₂`, `E₄`, `E₆`.
* `nSigmaCoeff k`: the coefficients `n σₖ(n)`.

## Main statements

* `IsPolyBounded.tendsto_qSeries`, `IsPolyBounded.qSeries_eq_add`, `IsPolyBounded.D_qSeries`,
  `IsPolyBounded.qSeries_pos`: limit at `i∞`, shift, termwise derivative, positivity.
* `E₂_eq_qSeries`, `E₄_eq_qSeries`, `E₆_eq_qSeries`.

## References

* [Lee] S. Lee, *Algebraic proof of modular form inequalities for optimal sphere packings*,
  arXiv:2406.14659, Section 4.
-/

namespace MathlibExt.QSeries
open ModularForm (E₄ E₆)
open EisensteinSeries

open MathlibExt.ImaginaryAxis MathlibExt.QSeries MathlibExt.Quasimodular
  MathlibExt.SerreDerivative MathlibExt.ThetaConstants

open UpperHalfPlane hiding I
open Complex Filter Topology

open scoped Real ModularForm Manifold Derivative ArithmeticFunction.sigma MatrixGroups
  CongruenceSubgroup

noncomputable section

/-- For $a : \mathbb{N} \to \mathbb{C}$, the $q$-series
$z \mapsto \sum_{n \ge 0} a_n e^{2\pi i n z}$ on $\mathbb{H}$ (with Lean's convention that the sum
of a non-summable family is $0$). -/
@[expose] public def qSeries (a : ℕ → ℂ) (z : ℍ) : ℂ :=
  ∑' n : ℕ, a n * cexp (2 * π * I * n * z)

/-- A sequence $a : \mathbb{N} \to \mathbb{C}$ is polynomially bounded: there are a real $C$ and
$k \in \mathbb{N}$ with $\lvert a_n\rvert \le C (n + 1)^k$ for every $n \in \mathbb{N}$. -/
@[expose] public def IsPolyBounded (a : ℕ → ℂ) : Prop :=
  ∃ (C : ℝ) (k : ℕ), ∀ n, ‖a n‖ ≤ C * ((n : ℝ) + 1) ^ k

private lemma succ_pow_le (k n : ℕ) : ((n : ℝ) + 1) ^ k ≤ 2 ^ k * ((n : ℝ) ^ k + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_add, one_pow]
    have h0 : (0 : ℝ) ≤ (0 : ℝ) ^ k := pow_nonneg le_rfl k
    have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  · have h1 : (n : ℝ) + 1 ≤ 2 * n := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    calc ((n : ℝ) + 1) ^ k ≤ (2 * n) ^ k := pow_le_pow_left₀ (by positivity) h1 k
      _ = 2 ^ k * (n : ℝ) ^ k := mul_pow _ _ _
      _ ≤ 2 ^ k * ((n : ℝ) ^ k + 1) := by
        have : (0 : ℝ) ≤ 2 ^ k := by positivity
        nlinarith

private lemma summable_succ_pow_mul_geometric (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ k * r ^ n) := by
  have hr' : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hs : Summable (fun n : ℕ => 2 ^ k * ((n : ℝ) ^ k * r ^ n + r ^ n)) :=
    ((summable_pow_mul_geometric_of_norm_lt_one k hr').add
      (summable_geometric_of_lt_one hr0 hr)).mul_left _
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
  have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
  calc ((n : ℝ) + 1) ^ k * r ^ n ≤ 2 ^ k * ((n : ℝ) ^ k + 1) * r ^ n :=
        mul_le_mul_of_nonneg_right (succ_pow_le k n) hrn
    _ = _ := by ring

private lemma const_nonneg {a : ℕ → ℂ} {C : ℝ} {k : ℕ}
    (h : ∀ n, ‖a n‖ ≤ C * ((n : ℝ) + 1) ^ k) : 0 ≤ C := by
  have := (norm_nonneg _).trans (h 0)
  simpa using this

/-- If $a : \mathbb{N} \to \mathbb{C}$ is polynomially bounded, then so is
$n \mapsto a_{n+1}$. -/
public theorem IsPolyBounded.shift {a : ℕ → ℂ} (ha : IsPolyBounded a) :
    IsPolyBounded (fun n => a (n + 1)) := by
  obtain ⟨C, k, h⟩ := ha
  have hC := const_nonneg h
  refine ⟨C * 2 ^ k, k, fun n => ?_⟩
  have h1 : ((n + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by
    push_cast
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  calc ‖a (n + 1)‖ ≤ C * (((n + 1 : ℕ) : ℝ) + 1) ^ k := h (n + 1)
    _ ≤ C * (2 * ((n : ℝ) + 1)) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 k) hC
    _ = C * 2 ^ k * ((n : ℝ) + 1) ^ k := by rw [mul_pow]; ring

/-- If $a : \mathbb{N} \to \mathbb{C}$ is polynomially bounded, then so is $n \mapsto n\,a_n$. -/
public theorem IsPolyBounded.nat_mul {a : ℕ → ℂ} (ha : IsPolyBounded a) :
    IsPolyBounded (fun n => (n : ℂ) * a n) := by
  obtain ⟨C, k, h⟩ := ha
  have hC := const_nonneg h
  refine ⟨C, k + 1, fun n => ?_⟩
  rw [norm_mul, Complex.norm_natCast, pow_succ]
  have hn : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  calc (n : ℝ) * ‖a n‖ ≤ ((n : ℝ) + 1) * (C * ((n : ℝ) + 1) ^ k) :=
        mul_le_mul hn (h n) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- If $a : \mathbb{N} \to \mathbb{C}$ is polynomially bounded and $c \in \mathbb{C}$, then
$n \mapsto c\,a_n$ is polynomially bounded. -/
public theorem IsPolyBounded.const_mul {a : ℕ → ℂ} (c : ℂ) (ha : IsPolyBounded a) :
    IsPolyBounded (fun n => c * a n) := by
  obtain ⟨C, k, h⟩ := ha
  refine ⟨‖c‖ * C, k, fun n => ?_⟩
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h n) (norm_nonneg c)

/-- Changing the constant coefficient keeps coefficients polynomially bounded. -/
private theorem IsPolyBounded.update_zero {a : ℕ → ℂ} (c : ℂ) (ha : IsPolyBounded a) :
    IsPolyBounded (fun n => if n = 0 then c else a n) := by
  obtain ⟨C, k, h⟩ := ha
  have hC := const_nonneg h
  refine ⟨‖c‖ + C, k, fun n => ?_⟩
  have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ k :=
    one_le_pow₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  change ‖(if n = 0 then c else a n)‖ ≤ _
  split_ifs
  · nlinarith [norm_nonneg c]
  · nlinarith [h n, norm_nonneg c]

/-- The divisor sums `σₖ(n)` are polynomially bounded. -/
private theorem isPolyBounded_sigma (k : ℕ) : IsPolyBounded (fun n => (σ k n : ℂ)) := by
  refine ⟨1, k + 1, fun n => ?_⟩
  rw [Complex.norm_natCast, one_mul]
  have h : (σ k n : ℝ) ≤ (n : ℝ) ^ (k + 1) := by
    exact_mod_cast ArithmeticFunction.sigma_le_pow_succ k n
  exact h.trans (pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) _)

/-- If $a : \mathbb{N} \to \mathbb{C}$ is polynomially bounded, then for every $z \in \mathbb{H}$
the family $n \mapsto a_n e^{2\pi i n z}$ is summable. -/
public theorem IsPolyBounded.summable {a : ℕ → ℂ} (ha : IsPolyBounded a) (z : ℍ) :
    Summable (fun n : ℕ => a n * cexp (2 * π * I * n * z)) := by
  obtain ⟨C, k, h⟩ := ha
  set r : ℝ := ‖cexp (2 * π * I * z)‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one z
  refine Summable.of_norm_bounded ((summable_succ_pow_mul_geometric k hr0 hr1).mul_left C)
    (fun n => ?_)
  rw [norm_mul, exp_aux, norm_pow, ← hr]
  calc ‖a n‖ * r ^ n ≤ C * ((n : ℝ) + 1) ^ k * r ^ n :=
        mul_le_mul_of_nonneg_right (h n) (pow_nonneg hr0 n)
    _ = _ := by ring

/-- If $a : \mathbb{N} \to \mathbb{C}$ is polynomially bounded, then
$\sum_{n \ge 0} a_n e^{2\pi i n z} \to a_0$ as $\operatorname{Im} z \to \infty$. -/
public theorem IsPolyBounded.tendsto_qSeries {a : ℕ → ℂ} (ha : IsPolyBounded a) :
    Tendsto (qSeries a) atImInfty (𝓝 (a 0)) := by
  obtain ⟨C, k, h⟩ := ha
  set r : ℝ := Real.exp (-2 * π) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  have hs : Summable fun n : ℕ => ‖a n‖ * Real.exp (-2 * π * n) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((summable_succ_pow_mul_geometric k hr0 hr1).mul_left C)
    rw [show Real.exp (-2 * π * n) = r ^ n by
      rw [hr, ← Real.exp_nat_mul]; ring_nf]
    calc ‖a n‖ * r ^ n ≤ C * ((n : ℝ) + 1) ^ k * r ^ n :=
          mul_le_mul_of_nonneg_right (h n) (pow_nonneg hr0 n)
      _ = _ := by ring
  refine (tendsto_tsum_mul_cexp_atImInfty a hs).congr (fun z => ?_)
  exact tsum_congr fun n => by ring_nf

/-- Splitting off the constant term: if $a : \mathbb{N} \to \mathbb{C}$ is polynomially bounded,
then for $z \in \mathbb{H}$ and $q = e^{2\pi i z}$,
$\sum_{n \ge 0} a_n q^n = a_0 + q \sum_{n \ge 0} a_{n+1} q^n$. -/
public theorem IsPolyBounded.qSeries_eq_add {a : ℕ → ℂ} (ha : IsPolyBounded a) (z : ℍ) :
    qSeries a z = a 0 + cexp (2 * π * I * z) * qSeries (fun n => a (n + 1)) z := by
  unfold qSeries
  rw [(ha.summable z).tsum_eq_zero_add, ← tsum_mul_left]
  congr 1
  · simp
  · refine tsum_congr fun n => ?_
    rw [mul_left_comm (cexp _), ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-- For $c \in \mathbb{C}$, $a : \mathbb{N} \to \mathbb{C}$ and $z \in \mathbb{H}$,
$\sum_{n \ge 0} c\,a_n e^{2\pi i n z} = c \sum_{n \ge 0} a_n e^{2\pi i n z}$, with no summability
hypothesis (a non-summable sum is $0$ on both sides). -/
public theorem qSeries_const_mul (c : ℂ) (a : ℕ → ℂ) (z : ℍ) :
    qSeries (fun n => c * a n) z = c * qSeries a z := by
  unfold qSeries
  rw [← tsum_mul_left]
  exact tsum_congr fun n => by ring

/-- Termwise differentiation: if $a : \mathbb{N} \to \mathbb{C}$ is polynomially bounded, then for
$z \in \mathbb{H}$, $D\big(w \mapsto \sum_{n \ge 0} a_n e^{2\pi i n w}\big)(z) =
\sum_{n \ge 0} n\,a_n e^{2\pi i n z}$, where $D = \frac{1}{2\pi i}\frac{d}{dz}$. -/
public theorem IsPolyBounded.D_qSeries {a : ℕ → ℂ} (ha : IsPolyBounded a) (z : ℍ) :
    D (qSeries a) z = qSeries (fun n => (n : ℂ) * a n) z := by
  obtain ⟨C, k, h⟩ := ha
  have hC := const_nonneg h
  refine D_qexp_tsum a z (fun K hK hKc => ?_)
  obtain ⟨δ, hδ_pos, hδ_le⟩ := IsCompact.exists_forall_le' (s := K) hKc
    Complex.continuous_im.continuousOn (a := (0 : ℝ)) (fun w hw => hK hw)
  set r : ℝ := Real.exp (-2 * π * δ)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  refine ⟨fun n => 2 * π * C * (((n : ℝ) + 1) ^ (k + 1) * r ^ n),
    (summable_succ_pow_mul_geometric (k + 1) hr0 hr1).mul_left _, fun n w => ?_⟩
  have hexp := norm_cexp_two_pi_I_mul_nat_mul_le_pow_of_le_im n (hδ_le w.1 w.2)
  have h2 : ‖(2 * π * I * (n : ℂ) : ℂ)‖ = 2 * π * (n : ℝ) := by
    simp [Real.norm_of_nonneg Real.pi_pos.le, mul_left_comm, mul_comm]
  rw [norm_mul, norm_mul, h2]
  have hA : ‖a n‖ * (2 * π * n) ≤ C * ((n : ℝ) + 1) ^ k * (2 * π * ((n : ℝ) + 1)) :=
    mul_le_mul (h n) (by nlinarith [Real.pi_pos]) (by positivity)
      (mul_nonneg hC (by positivity))
  calc ‖a n‖ * (2 * π * n) * ‖cexp (2 * π * I * n * w.1)‖
      ≤ C * ((n : ℝ) + 1) ^ k * (2 * π * ((n : ℝ) + 1)) * r ^ n :=
        mul_le_mul hA hexp (norm_nonneg _)
          (mul_nonneg (mul_nonneg hC (by positivity)) (by positivity))
    _ = _ := by ring

/-- Let $a : \mathbb{N} \to \mathbb{C}$ be polynomially bounded, with every $a_n$ a nonnegative
real number and $\operatorname{Re} a_m > 0$ for some $m$. Then for every $t > 0$ the value of
$\sum_{n \ge 0} a_n e^{2\pi i n z}$ at $z = it$ is real and positive. -/
public theorem IsPolyBounded.qSeries_pos {a : ℕ → ℂ} (ha : IsPolyBounded a)
    (hreal : ∀ n, (a n).im = 0) (hnonneg : ∀ n, 0 ≤ (a n).re) {m : ℕ} (hm : 0 < (a m).re) :
    ResToImagAxis.Pos (qSeries a) := by
  have hterm : ∀ (t : ℝ) (n : ℕ), a n * cexp (2 * π * I * n * (I * t)) =
      (((a n).re * Real.exp (-2 * π * n * t) : ℝ) : ℂ) := by
    intro t n
    have hq : cexp (2 * π * I * n * (I * t)) = (Real.exp (-2 * π * n * t) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring_nf
      rw [I_sq]
      ring
    have ha' : a n = ((a n).re : ℂ) := Complex.ext (by simp) (by simp [hreal n])
    rw [hq]
    conv_lhs => rw [ha']
    push_cast
    ring
  have hval : ∀ t : ℝ, ∀ ht : 0 < t, (qSeries a).resToImagAxis t =
      ((∑' n : ℕ, (a n).re * Real.exp (-2 * π * n * t) : ℝ) : ℂ) := by
    intro t ht
    simp only [Function.resToImagAxis, ht, ↓reduceDIte, qSeries]
    rw [Complex.ofReal_tsum]
    exact tsum_congr fun n => hterm t n
  have hsum : ∀ t : ℝ, 0 < t → Summable fun n : ℕ => (a n).re * Real.exp (-2 * π * n * t) := by
    intro t ht
    refine (ha.summable ⟨I * t, by simp [ht]⟩).norm.congr fun n => ?_
    rw [UpperHalfPlane.coe_mk, hterm, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (hnonneg n) (Real.exp_pos _).le)]
  refine ⟨fun t ht => by rw [hval t ht, Complex.ofReal_im], fun t ht => ?_⟩
  rw [hval t ht, Complex.ofReal_re]
  exact (hsum t ht).tsum_pos (fun n => mul_nonneg (hnonneg n) (Real.exp_pos _).le) m
    (mul_pos hm (Real.exp_pos _))

/-! ### The `q`-expansions of `E₂`, `E₄`, `E₆` -/

/-- The $q$-coefficients of $E_2$: $a_0 = 1$ and $a_n = -24\,\sigma_1(n)$ for $n \ge 1$. -/
@[expose] public def e₂Coeff (n : ℕ) : ℂ := if n = 0 then 1 else -24 * σ 1 n

/-- The $q$-coefficients of $E_4$: $a_0 = 1$ and $a_n = 240\,\sigma_3(n)$ for $n \ge 1$. -/
@[expose] public def e₄Coeff (n : ℕ) : ℂ := if n = 0 then 1 else 240 * σ 3 n

/-- The $q$-coefficients of $E_6$: $a_0 = 1$ and $a_n = -504\,\sigma_5(n)$ for $n \ge 1$. -/
@[expose] public def e₆Coeff (n : ℕ) : ℂ := if n = 0 then 1 else -504 * σ 5 n

/-- For $k \in \mathbb{N}$, the coefficients $n \mapsto n\,\sigma_k(n)$, $n \in \mathbb{N}$. -/
@[expose] public def nSigmaCoeff (k n : ℕ) : ℂ := n * σ k n

/-- The $q$-coefficients `e₂Coeff` of $E_2$ ($1$, then $-24\,\sigma_1(n)$) are polynomially
bounded. -/
public theorem isPolyBounded_e₂Coeff : IsPolyBounded e₂Coeff :=
  ((isPolyBounded_sigma 1).const_mul (-24)).update_zero 1

/-- The $q$-coefficients `e₄Coeff` of $E_4$ ($1$, then $240\,\sigma_3(n)$) are polynomially
bounded. -/
public theorem isPolyBounded_e₄Coeff : IsPolyBounded e₄Coeff :=
  ((isPolyBounded_sigma 3).const_mul 240).update_zero 1

/-- The $q$-coefficients `e₆Coeff` of $E_6$ ($1$, then $-504\,\sigma_5(n)$) are polynomially
bounded. -/
public theorem isPolyBounded_e₆Coeff : IsPolyBounded e₆Coeff :=
  ((isPolyBounded_sigma 5).const_mul (-504)).update_zero 1

/-- For every $k \in \mathbb{N}$, the coefficients $n\,\sigma_k(n)$ are polynomially bounded. -/
public theorem isPolyBounded_nSigmaCoeff (k : ℕ) : IsPolyBounded (nSigmaCoeff k) :=
  (isPolyBounded_sigma k).nat_mul

/-- The $q$-expansion of $E_2$: for $z \in \mathbb{H}$,
$E_2(z) = 1 - 24 \sum_{n \ge 1} \sigma_1(n)\, e^{2\pi i n z}$, the $q$-series with coefficients
`e₂Coeff`. -/
public theorem E₂_eq_qSeries (z : ℍ) : E2 z = qSeries e₂Coeff z := by
  simpa [qSeries, e₂Coeff] using E₂_eq_qexp z

private lemma one_mem_strictPeriods :
    (1 : ℝ) ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp

private lemma qParam_one_pow (z : ℍ) (n : ℕ) :
    (Function.Periodic.qParam (1 : ℝ) z) ^ n = cexp (2 * π * I * n * z) := by
  simpa [Function.Periodic.qParam, mul_assoc, mul_left_comm, mul_comm] using
    (Complex.exp_nat_mul (2 * π * I * z) n).symm

private lemma hasSum_qExpansion_level_one {k : ℤ} (f : ModularForm 𝒮ℒ k) (z : ℍ) :
    HasSum (fun n : ℕ => (qExpansion (1 : ℝ) f).coeff n * cexp (2 * π * I * n * z)) (f z) := by
  have : Fact (IsCusp OnePoint.infty (𝒮ℒ : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨_root_.Subgroup.isCusp_of_mem_strictPeriods (h := 1) one_pos one_mem_strictPeriods⟩
  have hper : Function.Periodic ((f : ℍ → ℂ) ∘ ofComplex) (1 : ℝ) :=
    SlashInvariantFormClass.periodic_comp_ofComplex (f := f) one_mem_strictPeriods
  have hsum := UpperHalfPlane.hasSum_qExpansion (f := (f : ℍ → ℂ)) (h := (1 : ℝ)) one_pos hper
    (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty (f := f)) z
  have hfun : (fun n : ℕ => (qExpansion (1 : ℝ) f).coeff n •
      Function.Periodic.qParam (1 : ℝ) z ^ n) =
      fun n : ℕ => (qExpansion (1 : ℝ) f).coeff n * cexp (2 * π * I * n * z) :=
    funext fun n => by rw [smul_eq_mul, qParam_one_pow]
  rw [hfun] at hsum
  exact hsum

/-- The $q$-expansion of $E_4$: for $z \in \mathbb{H}$,
$E_4(z) = 1 + 240 \sum_{n \ge 1} \sigma_3(n)\, e^{2\pi i n z}$, the $q$-series with coefficients
`e₄Coeff`. -/
public theorem E₄_eq_qSeries (z : ℍ) : E₄ z = qSeries e₄Coeff z := by
  refine (hasSum_qExpansion_level_one E₄ z).tsum_eq.symm.trans (tsum_congr fun n => ?_)
  have hc : (qExpansion (1 : ℝ) E₄).coeff n = e₄Coeff n := by
    simpa [e₄Coeff] using congr_fun E4_q_exp n
  rw [hc]

/-- The $q$-expansion of $E_6$: for $z \in \mathbb{H}$,
$E_6(z) = 1 - 504 \sum_{n \ge 1} \sigma_5(n)\, e^{2\pi i n z}$, the $q$-series with coefficients
`e₆Coeff`. -/
public theorem E₆_eq_qSeries (z : ℍ) : E₆ z = qSeries e₆Coeff z := by
  refine (hasSum_qExpansion_level_one E₆ z).tsum_eq.symm.trans (tsum_congr fun n => ?_)
  have hc : (qExpansion (1 : ℝ) E₆).coeff n = e₆Coeff n := by
    simpa [e₆Coeff] using congr_fun E6_q_exp n
  rw [hc]

/-- For every $k \in \mathbb{N}$ and $t > 0$, the $q$-series
$\sum_{n \ge 1} n\,\sigma_k(n)\, e^{2\pi i n z}$ takes a real and positive value at $z = it$. -/
public theorem qSeries_nSigmaCoeff_pos (k : ℕ) : ResToImagAxis.Pos (qSeries (nSigmaCoeff k)) :=
  (isPolyBounded_nSigmaCoeff k).qSeries_pos (m := 1)
    (fun n => by simp [nSigmaCoeff, ← Nat.cast_mul])
    (fun n => by simp [nSigmaCoeff, ← Nat.cast_mul])
    (by simp [nSigmaCoeff])

end

end MathlibExt.QSeries
