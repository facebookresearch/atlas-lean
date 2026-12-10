/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MMatrix
import Domains.Biology.Dynamics.PlanarStability
import MathlibExt.Algebra.Polynomial.RouthHurwitzCubic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Wave instability needs at least three components

An `n`-component reaction–diffusion system `∂ₜ u = D ∇² u + f(u)` with diagonal diffusion matrix
`D = diag(D₁, …, Dₙ)`, `Dᵢ ≥ 0`, linearized at a homogeneous equilibrium `P` with Jacobian
`J = J_u f(P)`, evolves the Fourier mode with `|k|² = μ` under `J - μ D`. The equilibrium is
stable without diffusion when `J` is Hurwitz. A *wave (neutral) mode* is a `μ > 0` at which
`J - μ D` has eigenvalues `±iω`, `ω ≠ 0`; a *wave instability* is a `μ > 0` at which `J - μ D`
has a nonreal eigenvalue with positive real part.

## Main definitions

* `HasImaginaryPair`: a pair `±iω`, `ω ≠ 0`, of eigenvalues.
* `HasUnstableNonrealPair`: a nonreal pair of eigenvalues with positive real part.
* `HasWaveInstability`: some stable `n × n` Jacobian and diffusion rates give such a pair.

## Main results

* `waveNeutralMode_needs_three_components`: for two components every nonreal eigenvalue of
  `J - μ D` has negative real part, so there is no wave neutral mode and no wave instability; for
  three components with a `2 × 2` principal submatrix of positive trace and determinant, some
  diffusion rates give a wave neutral mode; so three is the least number of components with a
  wave neutral mode.

## Implementation notes

* The definitions keep the names, the namespace and the docstrings they had in
  `WantedExt.Biology.WaveInstabilityWanted`, which states the stronger crossing statement of a
  sibling page; the theorem is new and lives in `Domains.Biology.Dynamics.WaveInstability`.
* The proofs are derived here. For two components the trace of `J - μ D` is negative, and a
  nonreal eigenvalue of a real `2 × 2` matrix has half the trace as its real part.
* For three components the eigenvalues of `J - μ D` are the roots of
  `z³ + a₂ z² + a₁ z + a₀`. With `D` the diagonal matrix with entry `1` at the remaining index
  `i₃` and `0` elsewhere, `a₂ = T + μ`, `a₁ = E - s μ` and `a₀ = Δ + m μ`, where `T`, `E` and `Δ`
  are the coefficients at `μ = 0`, `s = J i₁ i₁ + J i₂ i₂` and `m` is the principal minor on
  `{i₁, i₂}`. The Routh–Hurwitz criterion (`MetaMathlibExt.routhHurwitzCubic_iff`) for the stable
  `J` gives `T, Δ > 0` and `T E > Δ`, so `h(μ) = a₂ a₁ - a₀` is a quadratic with `h(0) > 0` and
  leading coefficient `-s < 0`. At its positive root `μ*` the cubic is `(z² + a₁) (z + a₂)` with
  `a₁ = a₀ / a₂ > 0`, so `±i √a₁` are eigenvalues. The source locates such a root with the
  intermediate value theorem; here it is explicit.
* Three is attained by `J = [[1, 0, 1], [0, 2, 1], [8, -27, -6]]`, whose characteristic
  polynomial is `(z + 1)³` and whose first two diagonal entries and leading `2 × 2` minor are
  positive. One or no component gives no nonreal eigenvalue at all.

## References

* E. Villar-Sepúlveda and A. R. Champneys, *General conditions for Turing and wave instabilities
  in reaction–diffusion systems*, J. Math. Biol. 86 (2023), 39, doi:10.1007/s00285-023-01870-3,
  PMC9884266: Section 3, "Wave instability for n≤3", Lemma 8 and its proof, Lemmas 9 and 11, and
  Proposition 1 and its proof.
-/

@[expose] public section

namespace WantedExt.Biology.WaveInstabilityWanted

/-- A real square matrix `M` has a pair `±iω`, `ω ≠ 0`, of nonzero purely imaginary complex
eigenvalues. For `M = J - μ D` this says that `μ` is a wave (neutral) mode. -/
def HasImaginaryPair {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ ω : ℝ, ω ≠ 0 ∧ (ω : ℂ) * Complex.I ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) ∧
    -((ω : ℂ) * Complex.I) ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ))

/-- A real square matrix `M` has a nonreal pair `z, z̄` of complex eigenvalues with positive real
part. For `M = J - μ D` this says that `μ` is a wave instability. -/
def HasUnstableNonrealPair {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ z ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)), z.im ≠ 0 ∧ 0 < z.re ∧
    starRingEnd ℂ z ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ))

/-- An `n`-component reaction–diffusion system has a wave instability around an equilibrium
that is stable without diffusion: there are a Hurwitz Jacobian `J`, diffusion rates
`D₁, …, Dₙ ≥ 0` and `μ > 0` such that `J - μ diag(D₁, …, Dₙ)` has a nonreal pair of eigenvalues
with positive real part. -/
def HasWaveInstability (n : ℕ) : Prop :=
  ∃ J : Matrix (Fin n) (Fin n) ℝ, J.IsHurwitz ∧
    ∃ d : Fin n → ℝ, (∀ i, 0 ≤ d i) ∧
      ∃ μ : ℝ, 0 < μ ∧ HasUnstableNonrealPair (J - μ • Matrix.diagonal d)

end WantedExt.Biology.WaveInstabilityWanted

namespace Domains.Biology.Dynamics.WaveInstability

open Matrix Polynomial
open WantedExt.Biology.WaveInstabilityWanted (HasImaginaryPair HasUnstableNonrealPair)

/-! ### Two components -/

section TwoComponents

open MathlibExt.Biology.Dynamics.PlanarStability

-- For two components every nonreal eigenvalue of `J - μ D` has negative real part.
private theorem re_neg_of_im_ne_zero_two {J : Matrix (Fin 2) (Fin 2) ℝ} (hJ : J.IsHurwitz)
    {d : Fin 2 → ℝ} (hd : ∀ i, 0 ≤ d i) {μ : ℝ} (hμ : 0 < μ) :
    ∀ z ∈ spectrum ℂ ((J - μ • diagonal d).map (algebraMap ℝ ℂ)), z.im ≠ 0 → z.re < 0 := by
  intro z hz him
  rw [mem_spectrum_iff_isCharRoot] at hz
  have htrJ := ((isHurwitz_iff_trace_neg_and_det_pos J).1 hJ).1
  have htr : (J - μ • diagonal d).trace < 0 := by
    rw [trace_sub, trace_smul, trace_diagonal, Fin.sum_univ_two, smul_eq_mul]
    nlinarith [mul_nonneg hμ.le (hd 0), mul_nonneg hμ.le (hd 1)]
  obtain ⟨-, h2⟩ := hz.re_im
  have := (mul_eq_zero.1 h2).resolve_left him
  linarith

end TwoComponents

/-! ### Three components -/

section ThreeComponents

-- The sum of the principal `2 × 2` minors of a `3 × 3` matrix.
private def minorSum (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  M 0 0 * M 1 1 - M 0 1 * M 1 0 + M 0 0 * M 2 2 - M 0 2 * M 2 0 + M 1 1 * M 2 2 - M 1 2 * M 2 1

-- The characteristic polynomial of a real `3 × 3` matrix.
private theorem charpoly_fin_three (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M.charpoly = X ^ 3 + C (-M.trace) * X ^ 2 + C (minorSum M) * X + C (-M.det) := by
  rw [Matrix.charpoly, Matrix.det_fin_three, Matrix.det_fin_three, trace_fin_three, minorSum]
  simp
  ring

private theorem charpoly_eq_of {M : Matrix (Fin 3) (Fin 3) ℝ} {a₂ a₁ a₀ : ℝ}
    (h₂ : -M.trace = a₂) (h₁ : minorSum M = a₁) (h₀ : -M.det = a₀) :
    M.charpoly = X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀ := by
  rw [charpoly_fin_three, h₂, h₁, h₀]

-- The complex eigenvalues of a real `3 × 3` matrix are the roots of its characteristic cubic.
private theorem mem_spectrum_iff_cubic {M : Matrix (Fin 3) (Fin 3) ℝ} {a₂ a₁ a₀ : ℝ}
    (h : M.charpoly = X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) (z : ℂ) :
    z ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) ↔
      z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = 0 := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, h]
  simp [Polynomial.IsRoot]

-- The Routh–Hurwitz criterion for a real `3 × 3` matrix.
private theorem isHurwitz_iff_cubic {M : Matrix (Fin 3) (Fin 3) ℝ} {a₂ a₁ a₀ : ℝ}
    (h : M.charpoly = X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) :
    M.IsHurwitz ↔ 0 < a₂ ∧ 0 < a₀ ∧ a₀ < a₂ * a₁ := by
  rw [← MetaMathlibExt.routhHurwitzCubic_iff]
  exact ⟨fun hM z hz => hM z ((mem_spectrum_iff_cubic h z).2 hz),
    fun hM z hz => hM z ((mem_spectrum_iff_cubic h z).1 hz)⟩

-- A family of cubics `z³ + (T + μ) z² + (E - s μ) z + (Δ + m μ)` with `T, Δ, s, m > 0` and
-- `T E > Δ` has, at the positive root of `(T + μ) (E - s μ) = Δ + m μ`, the roots `±i ω`.
private theorem exists_hasImaginaryPair {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {T E Δ s m : ℝ}
    (hA : ∀ μ, (A μ).charpoly = X ^ 3 + C (T + μ) * X ^ 2 + C (E - s * μ) * X + C (Δ + m * μ))
    (hT : 0 < T) (hΔ : 0 < Δ) (hTE : Δ < T * E) (hs : 0 < s) (hm : 0 < m) :
    ∃ μ, 0 < μ ∧ HasImaginaryPair (A μ) := by
  set b := E - T * s - m with hb
  set c := T * E - Δ with hc
  have hc0 : 0 < c := by linarith
  set disc := b ^ 2 + 4 * s * c with hdisc
  have hdisc0 : b ^ 2 < disc := by nlinarith
  have hsqrt : |b| < Real.sqrt disc := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hdisc0
  have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt (by nlinarith)
  set μ := (b + Real.sqrt disc) / (2 * s) with hμdef
  have hμ : 0 < μ := div_pos (by linarith [neg_abs_le b]) (by positivity)
  have hroot : s * μ ^ 2 - b * μ - c = 0 := by
    rw [hμdef]
    field_simp
    linear_combination hsq
  have hrel : (T + μ) * (E - s * μ) = Δ + m * μ := by
    linear_combination -hroot
  have ha₂ : 0 < T + μ := by linarith
  have ha₀ : 0 < Δ + m * μ := by positivity
  have ha₁ : 0 < E - s * μ := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos ha₂.le (not_lt.1 h)
    linarith
  set ω := Real.sqrt (E - s * μ) with hω
  have hω0 : 0 < ω := Real.sqrt_pos.2 ha₁
  have hω2 : ω ^ 2 = E - s * μ := Real.sq_sqrt ha₁.le
  have hω2c : (ω : ℂ) ^ 2 = ((E - s * μ : ℝ) : ℂ) := by exact_mod_cast hω2
  have hrelc : ((T + μ : ℝ) : ℂ) * ((E - s * μ : ℝ) : ℂ) = ((Δ + m * μ : ℝ) : ℂ) := by
    exact_mod_cast hrel
  have hI := Complex.I_sq
  refine ⟨μ, hμ, ω, hω0.ne', ?_, ?_⟩
  · rw [mem_spectrum_iff_cubic (hA μ)]
    linear_combination ((ω : ℂ) ^ 3 * Complex.I + ((T + μ : ℝ) : ℂ) * (ω : ℂ) ^ 2) * hI -
      ((ω : ℂ) * Complex.I + ((T + μ : ℝ) : ℂ)) * hω2c - hrelc
  · rw [mem_spectrum_iff_cubic (hA μ)]
    linear_combination (-(ω : ℂ) ^ 3 * Complex.I + ((T + μ : ℝ) : ℂ) * (ω : ℂ) ^ 2) * hI +
      ((ω : ℂ) * Complex.I - ((T + μ : ℝ) : ℂ)) * hω2c - hrelc

-- For three components, a `2 × 2` principal submatrix of positive trace and determinant gives
-- diffusion rates and a wave neutral mode.
private theorem three_components {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.IsHurwitz) {i₁ i₂ : Fin 3}
    (h12 : i₁ < i₂) (hs : 0 < J i₁ i₁ + J i₂ i₂)
    (hm : 0 < (J.submatrix ![i₁, i₂] ![i₁, i₂]).det) :
    ∃ d : Fin 3 → ℝ, (∀ i, 0 ≤ d i) ∧ d i₁ = 0 ∧ d i₂ = 0 ∧
      (∀ i, i ≠ i₁ → i ≠ i₂ → 0 < d i) ∧
      ∃ μ : ℝ, 0 < μ ∧ HasImaginaryPair (J - μ • diagonal d) := by
  obtain ⟨hT, hΔ, hTE⟩ := (isHurwitz_iff_cubic (charpoly_fin_three J)).1 hJ
  fin_cases i₁ <;> fin_cases i₂ <;> (try exact absurd h12 (by decide))
  · -- `{i₁, i₂} = {0, 1}`, `i₃ = 2`
    simp only [Fin.zero_eta, Fin.mk_one] at hs hm ⊢
    rw [Matrix.det_fin_two] at hm
    simp only [submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hm
    refine ⟨![0, 0, 1], fun i => by fin_cases i <;> simp, rfl, rfl,
      fun i h1 h2 => by fin_cases i <;> simp_all, ?_⟩
    refine exists_hasImaginaryPair (fun μ => charpoly_eq_of ?_ ?_ ?_) hT hΔ hTE hs hm
    · simp [Fin.sum_univ_three]
      ring
    · simp [minorSum]
      ring
    · simp [Matrix.det_fin_three]
      ring
  · -- `{i₁, i₂} = {0, 2}`, `i₃ = 1`
    simp only [Fin.zero_eta, Fin.reduceFinMk] at hs hm ⊢
    rw [Matrix.det_fin_two] at hm
    simp only [submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hm
    refine ⟨![0, 1, 0], fun i => by fin_cases i <;> simp, rfl, rfl,
      fun i h1 h2 => by fin_cases i <;> simp_all, ?_⟩
    refine exists_hasImaginaryPair (fun μ => charpoly_eq_of ?_ ?_ ?_) hT hΔ hTE hs hm
    · simp [Fin.sum_univ_three]
      ring
    · simp [minorSum]
      ring
    · simp [Matrix.det_fin_three]
      ring
  · -- `{i₁, i₂} = {1, 2}`, `i₃ = 0`
    simp only [Fin.mk_one, Fin.reduceFinMk] at hs hm ⊢
    rw [Matrix.det_fin_two] at hm
    simp only [submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hm
    refine ⟨![1, 0, 0], fun i => by fin_cases i <;> simp, rfl, rfl,
      fun i h1 h2 => by fin_cases i <;> simp_all, ?_⟩
    refine exists_hasImaginaryPair (fun μ => charpoly_eq_of ?_ ?_ ?_) hT hΔ hTE hs hm
    · simp [Fin.sum_univ_three]
      ring
    · simp [minorSum]
      ring
    · simp [Matrix.det_fin_three]
      ring

-- A stable `3 × 3` matrix whose leading `2 × 2` principal submatrix has positive trace and
-- determinant: its characteristic polynomial is `(z + 1)³`.
private theorem isHurwitz_example :
    (!![1, 0, 1; 0, 2, 1; 8, -27, -6] : Matrix (Fin 3) (Fin 3) ℝ).IsHurwitz := by
  rw [isHurwitz_iff_cubic (charpoly_fin_three _)]
  norm_num [trace_fin_three, minorSum, Matrix.det_fin_three]

end ThreeComponents

/-! ### Fewer than three components -/

private theorem not_hasImaginaryPair_zero (M : Matrix (Fin 0) (Fin 0) ℝ) :
    ¬ HasImaginaryPair M := by
  rintro ⟨ω, -, h, -⟩
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly, Matrix.det_isEmpty] at h
  simp at h

private theorem not_hasImaginaryPair_one (M : Matrix (Fin 1) (Fin 1) ℝ) :
    ¬ HasImaginaryPair M := by
  rintro ⟨ω, hω, h, -⟩
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly, Matrix.det_unique,
    Matrix.charmatrix_apply_eq] at h
  have h1 : (ω : ℂ) * Complex.I = ((M 0 0 : ℝ) : ℂ) := by
    simpa [Polynomial.IsRoot, sub_eq_zero] using h
  have h2 := congrArg Complex.im h1
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re,
    mul_one, mul_zero, add_zero] at h2
  exact hω h2

/-- **Wave instability needs at least three components.** For $n$ components, let $J$ be a real
$n \times n$ matrix whose complex eigenvalues all have negative real part (the Jacobian of the
kinetics at a homogeneous equilibrium that is stable without diffusion), let
$D = \operatorname{diag}(d_1, \dots, d_n)$ with $d_i \ge 0$ be a diagonal diffusion matrix and
let $\mu > 0$, the squared wavenumber $|k|^2$ of a Fourier mode, which evolves under $J - \mu D$.
A *wave neutral mode* is a pair $\pm i\omega$, $\omega \ne 0$, of eigenvalues of $J - \mu D$,
and a *wave instability* a nonreal eigenvalue of $J - \mu D$ with positive real part.

1. For $n = 2$, every nonreal eigenvalue of $J - \mu D$ has negative real part, so there is
   neither a wave neutral mode nor a wave instability.
2. For $n = 3$, if there are indices $i_1 < i_2$ such that the principal minors of $J$ satisfy
   $J_{i_1 i_1} + J_{i_2 i_2} > 0$ and $J_{i_1 i_1} J_{i_2 i_2} - J_{i_1 i_2} J_{i_2 i_1} > 0$,
   then there are diffusion rates with $d_{i_1} = d_{i_2} = 0 < d_{i_3}$, $i_3$ the remaining
   index, and a $\mu^* > 0$ such that $J - \mu^* D$ has eigenvalues $\pm i\omega$ with
   $\omega \ne 0$.
3. So $3$ is the least number of components $n$ for which some such $J$, some $D$ and some
   $\mu > 0$ give a wave neutral mode.

Source's version: the source calls a pure imaginary pair of eigenvalues, a wave neutral mode
here, a wave instability, and states in that sense that the minimum number of components the
system needs to develop wave instabilities is $3$.

Source: E. Villar-Sepúlveda and A. R. Champneys, "General conditions for Turing and wave
instabilities in reaction–diffusion systems", Journal of Mathematical Biology 86 (2023), 39,
Section 3, "Wave instability for n≤3": Lemma 8 and its proof for 1, and Proposition 1 and its
proof, with Lemmas 9 and 11, for 2 and 3; the value of $\mu^*$, the cases $n \le 1$ and the
matrix showing that $3$ is attained are derived here. -/
theorem waveNeutralMode_needs_three_components :
    (∀ J : Matrix (Fin 2) (Fin 2) ℝ, J.IsHurwitz →
      ∀ d : Fin 2 → ℝ, (∀ i, 0 ≤ d i) → ∀ μ : ℝ, 0 < μ →
        ¬ HasImaginaryPair (J - μ • Matrix.diagonal d) ∧
          ¬ HasUnstableNonrealPair (J - μ • Matrix.diagonal d) ∧
          ∀ z ∈ spectrum ℂ ((J - μ • Matrix.diagonal d).map (algebraMap ℝ ℂ)),
            z.im ≠ 0 → z.re < 0) ∧
    (∀ J : Matrix (Fin 3) (Fin 3) ℝ, J.IsHurwitz →
      ∀ i₁ i₂ : Fin 3, i₁ < i₂ → 0 < J i₁ i₁ + J i₂ i₂ →
        0 < (J.submatrix ![i₁, i₂] ![i₁, i₂]).det →
        ∃ d : Fin 3 → ℝ, (∀ i, 0 ≤ d i) ∧ d i₁ = 0 ∧ d i₂ = 0 ∧
          (∀ i, i ≠ i₁ → i ≠ i₂ → 0 < d i) ∧
          ∃ μ : ℝ, 0 < μ ∧ HasImaginaryPair (J - μ • Matrix.diagonal d)) ∧
    IsLeast {n : ℕ | ∃ J : Matrix (Fin n) (Fin n) ℝ, J.IsHurwitz ∧
      ∃ d : Fin n → ℝ, (∀ i, 0 ≤ d i) ∧ ∃ μ : ℝ, 0 < μ ∧
        HasImaginaryPair (J - μ • Matrix.diagonal d)} 3 := by
  have two : ∀ J : Matrix (Fin 2) (Fin 2) ℝ, J.IsHurwitz →
      ∀ d : Fin 2 → ℝ, (∀ i, 0 ≤ d i) → ∀ μ : ℝ, 0 < μ →
        ¬ HasImaginaryPair (J - μ • Matrix.diagonal d) ∧
          ¬ HasUnstableNonrealPair (J - μ • Matrix.diagonal d) ∧
          ∀ z ∈ spectrum ℂ ((J - μ • Matrix.diagonal d).map (algebraMap ℝ ℂ)),
            z.im ≠ 0 → z.re < 0 := by
    intro J hJ d hd μ hμ
    have h := re_neg_of_im_ne_zero_two hJ hd hμ
    refine ⟨?_, ?_, h⟩
    · rintro ⟨ω, hω, hz, -⟩
      have := h _ hz (by simpa using hω)
      simp at this
    · rintro ⟨z, hz, him, hre, -⟩
      linarith [h z hz him]
  refine ⟨two, fun J hJ i₁ i₂ => three_components hJ, ?_, ?_⟩
  · obtain ⟨d, hd, -, -, -, μ, hμ, h⟩ := three_components isHurwitz_example
      (i₁ := 0) (i₂ := 1) (by decide) (by norm_num) (by rw [Matrix.det_fin_two]; norm_num)
    exact ⟨_, isHurwitz_example, d, hd, μ, hμ, h⟩
  · rintro n ⟨J, hJ, d, hd, μ, hμ, h⟩
    by_contra hlt
    obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    · exact not_hasImaginaryPair_zero _ h
    · exact not_hasImaginaryPair_one _ h
    · exact (two J hJ d hd μ hμ).1 h

end Domains.Biology.Dynamics.WaveInstability
