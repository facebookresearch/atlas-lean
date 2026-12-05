/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.PlanarStability
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Eigenvalues of a planar matrix family crossing the imaginary axis

For a real `2 × 2` matrix `M`, the eigenvalues over `ℂ` are the roots of
`λ² - (tr M) λ + det M = 0`. When `(tr M)² < 4 det M` they are a non-real complex-conjugate pair
with real part `tr M / 2`. Hence, along a continuous family `J p` with `det J p₀ > 0` whose trace
changes sign at `p₀`, the pair crosses the imaginary axis at `p₀`: `J p` is Hurwitz on one side
and has an eigenvalue with positive real part on the other.

## Main results

* `spectrum_eq_conjPair`: the eigenvalues of `M` with `(tr M)² < 4 det M` are a non-real
  conjugate pair `z, z̄` with `Re z = tr M / 2`.
* `eigenvalues_cross_imaginaryAxis`: if `p ↦ J p` is continuous at `p₀`, `det J p₀ > 0` and
  `tr J p` changes sign from negative to positive at `p₀`, the eigenvalues of `J p` near `p₀` are
  a non-real conjugate pair with real part `tr J p / 2`; `J p` is Hurwitz before `p₀`, has an
  eigenvalue with positive real part after it, and has purely imaginary nonzero eigenvalues at
  `p₀`.

## References

* Y. Yang, C. Ma and J. Zu, *Coevolutionary dynamics of host-pathogen interaction with
  density-dependent mortality*, J. Math. Biol. 85 (2022), article 15, §3.1.2.
  <https://doi.org/10.1007/s00285-022-01782-8>
-/

@[expose] public section

open Filter Matrix
open scoped Topology

namespace Domains.Biology.Dynamics.PlanarTraceCrossing

open MathlibExt.Biology.Dynamics.PlanarStability

/-- **Complex eigenvalues of a planar matrix with negative discriminant.** For a real `2 × 2`
matrix `M` with `(tr M)² < 4 det M`, there is a non-real `z ∈ ℂ` with `Re z = tr M / 2` such that
the eigenvalues of `M` over `ℂ` are exactly `z` and its conjugate `z̄`.

Source: derived here, from the characteristic equation `λ² - (tr M) λ + det M = 0`. -/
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

This is the eigenvalue condition of a Hopf bifurcation of `x' = F(x, p)` at an equilibrium
with Jacobian `J p`; it does not by itself give periodic orbits.

Source: derived here; Yang, Ma and Zu (2022), §3.1.2, use it for the canonical equation of
host–pathogen coevolution. -/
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

end Domains.Biology.Dynamics.PlanarTraceCrossing
