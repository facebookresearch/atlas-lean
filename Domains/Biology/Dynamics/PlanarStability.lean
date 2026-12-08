/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Trace–determinant stability of planar linearizations

A real `2 × 2` matrix `M` with trace `τ = tr M` and determinant `Δ = det M` has characteristic
polynomial `z² - τ z + Δ`. This file collects the planar trace–determinant theory used by planar
models such as `Domains.Biology.Biophysics.FitzHughNagumo`, and relates it to
`Matrix.IsHurwitz` and to the complex eigenvalues of `M`.

## Main results

* **Eigenvalues.** `IsCharRoot τ Δ z`: `z ∈ ℂ` is a root of `z² - τ z + Δ`.
  `mem_spectrum_iff_isCharRoot`: the complex eigenvalues of `M` (the spectrum of its
  complexification, as in `Matrix.IsHurwitz`) are exactly the roots for `(tr M, det M)`;
  `exists_mulVec_eq_smul_iff_isCharRoot` and `mem_spectrum_iff_exists_mulVec_eq_smul` give the
  same in terms of complex eigenvectors. `IsCharRoot.re_neg`, `IsCharRoot.re_pos`,
  `IsCharRoot.re_eq_zero`, `IsCharRoot.im_eq_zero`, `IsCharRoot.im_ne_zero` and
  `exists_isCharRoot` locate the roots from the signs of `τ`, `Δ` and `τ² - 4Δ`;
  `spectrum_eq_conjPair`: for `(tr M)² < 4 det M` the eigenvalues of `M` are a non-real conjugate
  pair with real part `tr M / 2`.
* **Stability.** `isLinearlyStable_iff` is the planar Routh–Hurwitz criterion: every root lies in
  the open left half-plane iff `τ < 0 < Δ`. `isHurwitz_iff_isLinearlyStable` identifies
  `M.IsHurwitz` with `IsLinearlyStable (tr M) (det M)`, so `isHurwitz_iff_trace_neg_and_det_pos`:
  `M` is Hurwitz iff `tr M < 0 < det M`.
* **Instability.** `isLinearlyUnstable_iff`: some root lies in the open right half-plane iff
  `0 < τ` or `Δ < 0`; `exists_spectrum_re_pos_iff`: `M` has an eigenvalue with positive real part
  iff `0 < tr M` or `det M < 0`. `TuringPatterns.exists_eigenvalue_re_pos_iff` is the
  eigenvector form of the latter and is derived from it. `eigenvalues_cross_imaginaryAxis`: along
  a family `J p`, continuous at `p₀`, with `det J p₀ > 0` and trace changing sign from negative to
  positive at `p₀`, a conjugate pair of eigenvalues crosses the imaginary axis at `p₀`.
* **Classification.** `linearType τ Δ` sorts a planar linearization into saddle, degenerate,
  center, stable or unstable node, and stable or unstable focus (`linearType_eq_*_iff`);
  `isLinearlyStable_iff_linearType` and `isLinearlyUnstable_of_linearType` relate the classes to
  stability.
* **Special matrices.** For a triangular `M` (`M 0 1 = 0` or `M 1 0 = 0`),
  `mem_spectrum_iff_of_triangular` gives the eigenvalues as the diagonal entries and
  `linearType_of_triangular` the type from their signs; for `M 0 1 * M 1 0 ≥ 0` and `M 1 1 < 0`,
  `linearType_of_mul_offDiag_nonneg` gives the type from the sign of `det M`.

## References

* S. H. Strogatz, *Nonlinear Dynamics and Chaos*, 2nd ed., Westview Press (2015), Chapter 5.
-/

@[expose] public noncomputable section

open Matrix

namespace MathlibExt.Biology.Dynamics.PlanarStability

/-! ### Characteristic roots -/

/-- Roots `z ∈ ℂ` of the characteristic polynomial `z² - τ z + Δ` of a planar linear system with
trace `τ` and determinant `Δ`. -/
def IsCharRoot (τ Δ : ℝ) (z : ℂ) : Prop := z ^ 2 - τ * z + Δ = 0

section Roots

variable {τ Δ : ℝ} {z : ℂ}

theorem IsCharRoot.re_im (h : IsCharRoot τ Δ z) :
    z.re ^ 2 - z.im ^ 2 - τ * z.re + Δ = 0 ∧ z.im * (2 * z.re - τ) = 0 := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [pow_two] at h1 h2
  constructor <;> linarith

/-- If `τ < 0 < Δ`, every characteristic root lies in the open left half-plane. -/
theorem IsCharRoot.re_neg (h : IsCharRoot τ Δ z) (hτ : τ < 0) (hΔ : 0 < Δ) : z.re < 0 := by
  obtain ⟨h1, h2⟩ := h.re_im
  rcases mul_eq_zero.1 h2 with him | hre
  · rw [him] at h1
    by_contra hz
    push Not at hz
    nlinarith
  · linarith

/-- If `0 < τ` and `0 < Δ`, every characteristic root lies in the open right half-plane. -/
theorem IsCharRoot.re_pos (h : IsCharRoot τ Δ z) (hτ : 0 < τ) (hΔ : 0 < Δ) : 0 < z.re := by
  obtain ⟨h1, h2⟩ := h.re_im
  rcases mul_eq_zero.1 h2 with him | hre
  · rw [him] at h1
    by_contra hz
    push Not at hz
    nlinarith
  · linarith

/-- If `τ = 0 < Δ`, the characteristic roots are purely imaginary. -/
theorem IsCharRoot.re_eq_zero (h : IsCharRoot τ Δ z) (hτ : τ = 0) (hΔ : 0 < Δ) : z.re = 0 := by
  obtain ⟨h1, h2⟩ := h.re_im
  rcases mul_eq_zero.1 h2 with him | hre
  · rw [him, hτ] at h1
    nlinarith
  · linarith

/-- If `4 Δ ≤ τ²`, every characteristic root is real. -/
theorem IsCharRoot.im_eq_zero (h : IsCharRoot τ Δ z) (hd : 4 * Δ ≤ τ ^ 2) : z.im = 0 := by
  obtain ⟨h1, h2⟩ := h.re_im
  rcases mul_eq_zero.1 h2 with him | hre
  · exact him
  · have : z.re = τ / 2 := by linarith
    rw [this] at h1
    nlinarith [sq_nonneg z.im]

/-- If `τ² < 4 Δ`, no characteristic root is real. -/
theorem IsCharRoot.im_ne_zero (h : IsCharRoot τ Δ z) (hd : τ ^ 2 < 4 * Δ) : z.im ≠ 0 := by
  intro him
  obtain ⟨h1, -⟩ := h.re_im
  rw [him] at h1
  nlinarith [sq_nonneg (2 * z.re - τ)]

/-- A characteristic root with real part at least `τ / 2`, which is positive when `Δ < 0` and
nonnegative when `Δ ≤ 0` (an explicit root of the quadratic). -/
theorem exists_isCharRoot (τ Δ : ℝ) :
    ∃ z, IsCharRoot τ Δ z ∧ τ / 2 ≤ z.re ∧ (Δ < 0 → 0 < z.re) ∧ (Δ ≤ 0 → 0 ≤ z.re) := by
  by_cases hd : 4 * Δ ≤ τ ^ 2
  · set s := √(τ ^ 2 - 4 * Δ)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs : s ^ 2 = τ ^ 2 - 4 * Δ := Real.sq_sqrt (by linarith)
    refine ⟨(((τ + s) / 2 : ℝ) : ℂ), ?_, ?_, fun hΔ => ?_, fun hΔ => ?_⟩
    · unfold IsCharRoot
      have : ((τ + s) / 2) ^ 2 - τ * ((τ + s) / 2) + Δ = 0 := by nlinarith
      exact_mod_cast this
    · simp only [Complex.ofReal_re]; linarith
    · simp only [Complex.ofReal_re]
      nlinarith [sq_abs τ, abs_nonneg τ, neg_abs_le τ]
    · simp only [Complex.ofReal_re]
      nlinarith [sq_abs τ, abs_nonneg τ, neg_abs_le τ]
  · push Not at hd
    set s := √(4 * Δ - τ ^ 2)
    have hs : s ^ 2 = 4 * Δ - τ ^ 2 := Real.sq_sqrt (by linarith)
    refine ⟨⟨τ / 2, s / 2⟩, ?_, le_rfl, fun hΔ => by nlinarith, fun hΔ => by nlinarith⟩
    unfold IsCharRoot
    apply Complex.ext <;> simp [pow_two] <;> nlinarith

end Roots

/-! ### Eigenvalues of a real `2 × 2` matrix -/

/-- A real `2 × 2` matrix `M` has a complex eigenvector for `z` iff `z` is a root of
`z² - (tr M) z + det M`. -/
theorem exists_mulVec_eq_smul_iff_isCharRoot (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ M.map (↑) *ᵥ v = z • v) ↔ IsCharRoot M.trace M.det z := by
  have hdet : (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M.map Complex.ofReal).det =
      z ^ 2 - (M.trace : ℂ) * z + (M.det : ℂ) := by
    simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.map_apply]
    ring
  rw [IsCharRoot, ← hdet, ← Matrix.exists_mulVec_eq_zero_iff]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]

/-- The complex eigenvalues of a real `2 × 2` matrix `M` (the spectrum of its complexification, as
in `Matrix.IsHurwitz`) are exactly the roots of `z² - (tr M) z + det M`. -/
theorem mem_spectrum_iff_isCharRoot (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    z ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) ↔ IsCharRoot M.trace M.det z := by
  have hdet : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z - M.map (algebraMap ℝ ℂ)).det =
      z ^ 2 - (M.trace : ℂ) * z + (M.det : ℂ) := by
    simp [Algebra.algebraMap_eq_smul_one, Matrix.det_fin_two, Matrix.trace_fin_two]
    ring
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, hdet,
    IsCharRoot]

/-- The spectrum of a real `2 × 2` matrix consists of the values with a complex eigenvector. -/
theorem mem_spectrum_iff_exists_mulVec_eq_smul (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    z ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) ↔
      ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ M.map (↑) *ᵥ v = z • v :=
  (mem_spectrum_iff_isCharRoot M z).trans (exists_mulVec_eq_smul_iff_isCharRoot M z).symm

/-- **Complex eigenvalues of a planar matrix with negative discriminant.** For a real `2 × 2`
matrix `M` with `(tr M)² < 4 det M`, there is a non-real `z ∈ ℂ` with `Re z = tr M / 2` such that
the eigenvalues of `M` over `ℂ` are exactly `z` and its conjugate `z̄`.

Source: derived here, from the characteristic equation `z² - (tr M) z + det M = 0`. -/
theorem spectrum_eq_conjPair {M : Matrix (Fin 2) (Fin 2) ℝ} (h : M.trace ^ 2 < 4 * M.det) :
    ∃ z : ℂ, z.im ≠ 0 ∧ z.re = M.trace / 2 ∧
      ∀ w : ℂ, w ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) ↔ w = z ∨ w = starRingEnd ℂ z := by
  set τ := M.trace
  set Δ := M.det
  have hd : 0 < Δ - τ ^ 2 / 4 := by linarith
  set σ := Real.sqrt (Δ - τ ^ 2 / 4)
  have hσ : 0 < σ := Real.sqrt_pos.2 hd
  have hσ2 : σ ^ 2 = Δ - τ ^ 2 / 4 := Real.sq_sqrt hd.le
  have hroot : ∀ w : ℂ, IsCharRoot τ Δ w ↔ w.re = τ / 2 ∧ w.im ^ 2 = σ ^ 2 := by
    intro w
    constructor
    · intro hw
      obtain ⟨h1, h2⟩ := hw.re_im
      have him := hw.im_ne_zero h
      have hre : w.re = τ / 2 := by
        have := (mul_eq_zero.1 h2).resolve_left him
        linarith
      refine ⟨hre, ?_⟩
      rw [hre] at h1
      rw [hσ2]
      linarith
    · rintro ⟨hre, him⟩
      apply Complex.ext
      · simp only [Complex.add_re, Complex.sub_re, pow_two, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.zero_re]
        rw [hre, ← pow_two w.im, him, hσ2]
        ring
      · simp only [Complex.add_im, Complex.sub_im, pow_two, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.zero_im]
        rw [hre]
        ring
  refine ⟨⟨τ / 2, σ⟩, hσ.ne', rfl, fun w => ?_⟩
  rw [mem_spectrum_iff_isCharRoot, hroot]
  constructor
  · rintro ⟨hre, him⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 him with h1 | h1
    · left
      exact Complex.ext hre h1
    · right
      exact Complex.ext (by simpa using hre) (by simpa using h1)
  · rintro (rfl | rfl)
    · exact ⟨rfl, rfl⟩
    · exact ⟨by simp, by simp⟩

/-! ### Stability and instability -/

section Stability

variable {τ Δ : ℝ}

/-- Linear stability of a trace–determinant pair: every root of `z² - τ z + Δ` (every eigenvalue of
a `2 × 2` matrix with trace `τ` and determinant `Δ`) lies in the open left half-plane. For a
matrix this is `Matrix.IsHurwitz` (`isHurwitz_iff_isLinearlyStable`). -/
def IsLinearlyStable (τ Δ : ℝ) : Prop := ∀ z, IsCharRoot τ Δ z → z.re < 0

/-- Linear instability of a trace–determinant pair: some root of `z² - τ z + Δ` lies in the open
right half-plane. -/
def IsLinearlyUnstable (τ Δ : ℝ) : Prop := ∃ z, IsCharRoot τ Δ z ∧ 0 < z.re

/-- **Routh–Hurwitz for planar systems.** All roots lie in the open left half-plane iff `τ < 0`
and `Δ > 0`. -/
theorem isLinearlyStable_iff : IsLinearlyStable τ Δ ↔ τ < 0 ∧ 0 < Δ := by
  constructor
  · intro h
    obtain ⟨z, hz, h1, -, h3⟩ := exists_isCharRoot τ Δ
    have := h z hz
    refine ⟨by linarith, ?_⟩
    by_contra hΔ
    push Not at hΔ
    linarith [h3 hΔ]
  · rintro ⟨hτ, hΔ⟩ z hz
    exact hz.re_neg hτ hΔ

/-- For a real `2 × 2` matrix, `Matrix.IsHurwitz` is `IsLinearlyStable` of its trace and
determinant. -/
theorem isHurwitz_iff_isLinearlyStable (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.IsHurwitz ↔ IsLinearlyStable M.trace M.det := by
  simp only [Matrix.IsHurwitz, IsLinearlyStable, mem_spectrum_iff_isCharRoot]

/-- **Routh–Hurwitz for `2 × 2` matrices.** A real `2 × 2` matrix is Hurwitz iff its trace is
negative and its determinant positive. -/
theorem isHurwitz_iff_trace_neg_and_det_pos (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.IsHurwitz ↔ M.trace < 0 ∧ 0 < M.det := by
  rw [isHurwitz_iff_isLinearlyStable, isLinearlyStable_iff]

/-- **Instability criterion for planar systems.** Some root of `z² - τ z + Δ` lies in the open
right half-plane iff `τ > 0` or `Δ < 0`. -/
theorem isLinearlyUnstable_iff : IsLinearlyUnstable τ Δ ↔ 0 < τ ∨ Δ < 0 := by
  constructor
  · rintro ⟨z, hz, hre⟩
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hz.re_im
    rcases mul_eq_zero.1 h2 with him | hre'
    · rw [him] at h1
      nlinarith [mul_nonneg (neg_nonneg.2 hc.1) hre.le]
    · linarith
  · rintro (hτ | hΔ)
    · obtain ⟨z, hz, h1, -, -⟩ := exists_isCharRoot τ Δ
      exact ⟨z, hz, by linarith⟩
    · obtain ⟨z, hz, -, h2, -⟩ := exists_isCharRoot τ Δ
      exact ⟨z, hz, h2 hΔ⟩

/-- **Instability criterion for `2 × 2` matrices.** A real `2 × 2` matrix has a complex eigenvalue
with positive real part iff its trace is positive or its determinant negative. -/
theorem exists_spectrum_re_pos_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (∃ μ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)), 0 < μ.re) ↔ 0 < M.trace ∨ M.det < 0 := by
  rw [← isLinearlyUnstable_iff, IsLinearlyUnstable]
  simp only [mem_spectrum_iff_isCharRoot]

end Stability

/-! ### Eigenvalues crossing the imaginary axis -/

section Crossing

open Filter Topology

/-- **Eigenvalues of a planar matrix family crossing the imaginary axis.** Let `J p` be real
`2 × 2` matrices depending on a parameter `p`, with `p ↦ J p` continuous at `p₀`,
`det J p₀ > 0`, and `tr J p` crossing `0` from negative to positive at `p₀`: `tr J p < 0` for
`p < p₀` near `p₀`, `tr J p₀ = 0`, and `tr J p > 0` for `p > p₀` near `p₀`. Then:

* for `p` near `p₀`, the complex eigenvalues of `J p` are a non-real complex-conjugate pair
  `z, z̄` with real part `tr J p / 2`, which is negative before `p₀`, `0` at `p₀` and positive
  after it, so the pair crosses the imaginary axis at `p₀`;
* `J p` is Hurwitz for `p < p₀` near `p₀`, and for `p > p₀` near `p₀` it is not, having an
  eigenvalue with positive real part;
* at `p₀` every eigenvalue is purely imaginary and nonzero.

Source: derived here. -/
theorem eigenvalues_cross_imaginaryAxis {J : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {p₀ : ℝ}
    (hJ : ContinuousAt J p₀) (hdet : 0 < (J p₀).det) (htr : (J p₀).trace = 0)
    (hneg : ∀ᶠ p in 𝓝[<] p₀, (J p).trace < 0) (hpos : ∀ᶠ p in 𝓝[>] p₀, 0 < (J p).trace) :
    (∀ᶠ p in 𝓝 p₀, ∃ z : ℂ, z.im ≠ 0 ∧ z.re = (J p).trace / 2 ∧
        ∀ w : ℂ, w ∈ spectrum ℂ ((J p).map (algebraMap ℝ ℂ)) ↔ w = z ∨ w = starRingEnd ℂ z) ∧
      (∀ᶠ p in 𝓝[<] p₀, (J p).IsHurwitz) ∧
      (∀ᶠ p in 𝓝[>] p₀, ¬ (J p).IsHurwitz ∧
        ∃ w ∈ spectrum ℂ ((J p).map (algebraMap ℝ ℂ)), 0 < w.re) ∧
      ∀ w ∈ spectrum ℂ ((J p₀).map (algebraMap ℝ ℂ)), w.re = 0 ∧ w.im ≠ 0 := by
  have htrc : ContinuousAt (fun p => (J p).trace) p₀ :=
    (continuous_id.matrix_trace).continuousAt.comp hJ
  have hdetc : ContinuousAt (fun p => (J p).det) p₀ :=
    (continuous_id.matrix_det).continuousAt.comp hJ
  have hdisc : ∀ᶠ p in 𝓝 p₀, (J p).trace ^ 2 < 4 * (J p).det := by
    have hc : ContinuousAt (fun p => 4 * (J p).det - (J p).trace ^ 2) p₀ :=
      (continuousAt_const.mul hdetc).sub (htrc.pow 2)
    have h0 : 0 < 4 * (J p₀).det - (J p₀).trace ^ 2 := by rw [htr]; linarith
    filter_upwards [hc.eventually (lt_mem_nhds h0)] with p hp
    linarith
  have hdetpos : ∀ᶠ p in 𝓝 p₀, 0 < (J p).det := hdetc.eventually (lt_mem_nhds hdet)
  refine ⟨hdisc.mono fun p hp => spectrum_eq_conjPair hp, ?_, ?_, fun w hw => ?_⟩
  · filter_upwards [hneg, nhdsWithin_le_nhds hdetpos] with p h1 h2
    exact (isHurwitz_iff_trace_neg_and_det_pos _).2 ⟨h1, h2⟩
  · filter_upwards [hpos] with p h1
    refine ⟨fun hH => ?_, (exists_spectrum_re_pos_iff _).2 (Or.inl h1)⟩
    have := ((isHurwitz_iff_trace_neg_and_det_pos _).1 hH).1
    linarith
  · rw [mem_spectrum_iff_isCharRoot] at hw
    exact ⟨hw.re_eq_zero htr hdet, hw.im_ne_zero (by rw [htr]; linarith)⟩

end Crossing

/-! ### Trace–determinant classification -/

section Classification

variable {τ Δ : ℝ}

/-- Types of a planar linearization with trace `τ` and determinant `Δ`. -/
inductive LinearType
  /-- `Δ < 0`: real eigenvalues of opposite signs. -/
  | saddle
  /-- `Δ = 0`: a zero eigenvalue. -/
  | degenerate
  /-- `τ = 0 < Δ`: purely imaginary eigenvalues (a linear center; the equilibrium is
  nonhyperbolic). -/
  | center
  /-- `τ < 0 < Δ`, `4Δ ≤ τ²`: real negative eigenvalues. -/
  | stableNode
  /-- `τ < 0`, `τ² < 4Δ`: non-real eigenvalues with negative real part. -/
  | stableFocus
  /-- `0 < τ`, `0 < Δ ≤ τ²/4`: real positive eigenvalues. -/
  | unstableNode
  /-- `0 < τ`, `τ² < 4Δ`: non-real eigenvalues with positive real part. -/
  | unstableFocus
  deriving DecidableEq

/-- The trace–determinant classification of a planar linearization. -/
def linearType (τ Δ : ℝ) : LinearType :=
  if Δ < 0 then .saddle
  else if Δ = 0 then .degenerate
  else if τ = 0 then .center
  else if τ < 0 then (if 4 * Δ ≤ τ ^ 2 then .stableNode else .stableFocus)
  else (if 4 * Δ ≤ τ ^ 2 then .unstableNode else .unstableFocus)

theorem linearType_eq_saddle_iff : linearType τ Δ = .saddle ↔ Δ < 0 := by
  unfold linearType; split_ifs <;> grind

theorem linearType_eq_degenerate_iff : linearType τ Δ = .degenerate ↔ Δ = 0 := by
  unfold linearType; split_ifs <;> grind

theorem linearType_eq_center_iff : linearType τ Δ = .center ↔ 0 < Δ ∧ τ = 0 := by
  unfold linearType; split_ifs <;> grind

theorem linearType_eq_stableNode_iff :
    linearType τ Δ = .stableNode ↔ 0 < Δ ∧ τ < 0 ∧ 4 * Δ ≤ τ ^ 2 := by
  unfold linearType; split_ifs <;> grind

theorem linearType_eq_stableFocus_iff :
    linearType τ Δ = .stableFocus ↔ 0 < Δ ∧ τ < 0 ∧ τ ^ 2 < 4 * Δ := by
  unfold linearType; split_ifs <;> grind

theorem linearType_eq_unstableNode_iff :
    linearType τ Δ = .unstableNode ↔ 0 < Δ ∧ 0 < τ ∧ 4 * Δ ≤ τ ^ 2 := by
  unfold linearType; split_ifs <;> grind

theorem linearType_eq_unstableFocus_iff :
    linearType τ Δ = .unstableFocus ↔ 0 < Δ ∧ 0 < τ ∧ τ ^ 2 < 4 * Δ := by
  unfold linearType; split_ifs <;> grind

/-- The stable classes are exactly the linearly stable linearizations (all eigenvalues in the
open left half-plane). -/
theorem isLinearlyStable_iff_linearType :
    IsLinearlyStable τ Δ ↔ linearType τ Δ = .stableNode ∨ linearType τ Δ = .stableFocus := by
  rw [isLinearlyStable_iff, linearType_eq_stableNode_iff, linearType_eq_stableFocus_iff]
  constructor
  · rintro ⟨hτ, hΔ⟩
    rcases le_or_gt (4 * Δ) (τ ^ 2) with h | h
    exacts [Or.inl ⟨hΔ, hτ, h⟩, Or.inr ⟨hΔ, hτ, h⟩]
  · rintro (⟨hΔ, hτ, -⟩ | ⟨hΔ, hτ, -⟩) <;> exact ⟨hτ, hΔ⟩

/-- Saddles and unstable nodes and foci have an eigenvalue in the open right half-plane. -/
theorem isLinearlyUnstable_of_linearType
    (h : linearType τ Δ = .saddle ∨ linearType τ Δ = .unstableNode ∨
      linearType τ Δ = .unstableFocus) : IsLinearlyUnstable τ Δ := by
  rw [isLinearlyUnstable_iff]
  rw [linearType_eq_saddle_iff, linearType_eq_unstableNode_iff,
    linearType_eq_unstableFocus_iff] at h
  rcases h with h | ⟨-, h, -⟩ | ⟨-, h, -⟩
  exacts [Or.inr h, Or.inl h, Or.inl h]

/-- **Planar linearization: eigenvalues of a triangular matrix.** For a real `2 × 2` matrix `M`
with `M 0 1 = 0` or `M 1 0 = 0`, the complex eigenvalues of `M` (the spectrum of its
complexification) are its diagonal entries: `z ∈ ℂ` is one iff `z = M 0 0` or `z = M 1 1`.

Source: derived here. -/
theorem mem_spectrum_iff_of_triangular {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M 0 1 = 0 ∨ M 1 0 = 0)
    (z : ℂ) : z ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) ↔ z = (M 0 0 : ℂ) ∨ z = (M 1 1 : ℂ) := by
  rw [mem_spectrum_iff_isCharRoot, IsCharRoot, Matrix.trace_fin_two, Matrix.det_fin_two]
  have hprod : M 0 1 * M 1 0 = 0 := by rcases hM with h | h <;> simp [h]
  have e : z ^ 2 - ((M 0 0 + M 1 1 : ℝ) : ℂ) * z + ((M 0 0 * M 1 1 - M 0 1 * M 1 0 : ℝ) : ℂ) =
      (z - M 0 0) * (z - M 1 1) := by
    rw [hprod]; push_cast; ring
  rw [e, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- **Planar linearization: type of a triangular matrix.** For a real `2 × 2` matrix `M` with
`M 0 1 = 0` or `M 1 0 = 0`, `linearType (tr M) (det M)` is `stableNode` if `M 0 0 < 0` and
`M 1 1 < 0`, `unstableNode` if `M 0 0 > 0` and `M 1 1 > 0`, `saddle` if `M 0 0 * M 1 1 < 0`, and
`degenerate` if `M 0 0 * M 1 1 = 0`.

Source: derived here. -/
theorem linearType_of_triangular {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M 0 1 = 0 ∨ M 1 0 = 0) :
    (M 0 0 < 0 → M 1 1 < 0 → linearType M.trace M.det = .stableNode) ∧
    (0 < M 0 0 → 0 < M 1 1 → linearType M.trace M.det = .unstableNode) ∧
    (M 0 0 * M 1 1 < 0 → linearType M.trace M.det = .saddle) ∧
    (M 0 0 * M 1 1 = 0 → linearType M.trace M.det = .degenerate) := by
  have hprod : M 0 1 * M 1 0 = 0 := by rcases hM with h | h <;> simp [h]
  have htr : M.trace = M 0 0 + M 1 1 := Matrix.trace_fin_two M
  have hdet : M.det = M 0 0 * M 1 1 := by rw [Matrix.det_fin_two, hprod, sub_zero]
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h => ?_, fun h => ?_⟩
  · rw [linearType_eq_stableNode_iff, htr, hdet]
    exact ⟨mul_pos_of_neg_of_neg h1 h2, by linarith, by nlinarith [sq_nonneg (M 0 0 - M 1 1)]⟩
  · rw [linearType_eq_unstableNode_iff, htr, hdet]
    exact ⟨mul_pos h1 h2, by linarith, by nlinarith [sq_nonneg (M 0 0 - M 1 1)]⟩
  · rwa [linearType_eq_saddle_iff, hdet]
  · rwa [linearType_eq_degenerate_iff, hdet]

/-- **Planar linearization: type from the off-diagonal product.** For a real `2 × 2` matrix `M`
with `M 0 1 * M 1 0 ≥ 0` and `M 1 1 < 0`, `linearType (tr M) (det M)` is `saddle` if `det M < 0`
and `stableNode` if `det M > 0`; if `det M = 0`, it is `degenerate` and `tr M < 0`.

Source: derived here. -/
theorem linearType_of_mul_offDiag_nonneg (M : Matrix (Fin 2) (Fin 2) ℝ)
    (h01 : 0 ≤ M 0 1 * M 1 0) (h11 : M 1 1 < 0) :
    (M.det < 0 → linearType M.trace M.det = .saddle) ∧
    (0 < M.det → linearType M.trace M.det = .stableNode) ∧
    (M.det = 0 → linearType M.trace M.det = .degenerate ∧ M.trace < 0) := by
  rw [Matrix.det_fin_two, Matrix.trace_fin_two]
  refine ⟨fun h => (linearType_eq_saddle_iff).2 h, fun h => ?_, fun h => ?_⟩
  · have h00 : M 0 0 < 0 := by nlinarith
    exact (linearType_eq_stableNode_iff).2
      ⟨h, by linarith, by nlinarith [sq_nonneg (M 0 0 - M 1 1)]⟩
  · have h00 : M 0 0 ≤ 0 := by nlinarith
    exact ⟨(linearType_eq_degenerate_iff).2 h, by linarith⟩

end Classification

end MathlibExt.Biology.Dynamics.PlanarStability
