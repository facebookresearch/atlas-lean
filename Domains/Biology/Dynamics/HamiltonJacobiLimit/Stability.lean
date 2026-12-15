/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.ViscositySolution.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Order.Compact

/-!
# Stability of viscosity inequalities under uniform approximation

Draft. If continuous functions `U j` converge to `u` uniformly on closed balls of an open set
`Ω`, and every limit of maximizers of `U j - ψ` over a closed ball satisfies
`ψ_t ≤ H(z, ψ_x)` at the limit point, then `u` is a viscosity subsolution of
`D_t - H(z, D_x) = 0`; likewise for supersolutions with minimizers.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open Set Filter Topology Metric
open MathlibExt.Analysis.ViscositySolution

namespace Stability

/-- The quartic penalty `(z.1 - w.1)^4 + (z.2 - w.2)^4`. -/
def quart (w z : ℝ × ℝ) : ℝ := (z.1 - w.1) ^ 4 + (z.2 - w.2) ^ 4

theorem contDiff_quart (w : ℝ × ℝ) : ContDiff ℝ 1 (quart w) := by
  unfold quart; fun_prop

theorem quart_nonneg (w z : ℝ × ℝ) : 0 ≤ quart w z := by unfold quart; positivity

theorem quart_self (w : ℝ × ℝ) : quart w w = 0 := by simp [quart]

theorem hasFDerivAt_quart (w : ℝ × ℝ) : HasFDerivAt (quart w) (0 : (ℝ × ℝ) →L[ℝ] ℝ) w := by
  have h1 := (hasDerivAt_pow 4 (w.1 - w.1)).comp_hasFDerivAt w
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := w)).sub_const w.1)
  have h2 := (hasDerivAt_pow 4 (w.2 - w.2)).comp_hasFDerivAt w
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := w)).sub_const w.2)
  have := h1.add h2
  have h0 : ((4 : ℕ) : ℝ) * (0 : ℝ) ^ (4 - 1) = 0 := by norm_num
  rw [sub_self, sub_self, h0, zero_smul, zero_smul, add_zero] at this
  exact this

/-- A small quartic penalty forces closeness in the sup distance. -/
theorem dist_lt_of_quart_lt {w z : ℝ × ℝ} {ε : ℝ} (hε : 0 < ε) (h : quart w z < ε ^ 4) :
    dist z w < ε := by
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  unfold quart at h
  have h1 : (z.1 - w.1) ^ 4 < ε ^ 4 := by nlinarith [pow_two_nonneg ((z.2 - w.2) ^ 2)]
  have h2 : (z.2 - w.2) ^ 4 < ε ^ 4 := by nlinarith [pow_two_nonneg ((z.1 - w.1) ^ 2)]
  constructor
  · have := (pow_lt_pow_iff_left₀ (abs_nonneg (z.1 - w.1)) hε.le (by norm_num : (4 : ℕ) ≠ 0)).1
      (by rw [pow_abs, abs_of_nonneg (by positivity)]; exact h1)
    exact this
  · have := (pow_lt_pow_iff_left₀ (abs_nonneg (z.2 - w.2)) hε.le (by norm_num : (4 : ℕ) ≠ 0)).1
      (by rw [pow_abs, abs_of_nonneg (by positivity)]; exact h2)
    exact this

theorem exists_closedBall_of_isLocalMaxOn {u : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {x : ℝ × ℝ} (hx : x ∈ Ω) (h : IsLocalMaxOn u Ω x) :
    ∃ r > 0, closedBall x r ⊆ Ω ∧ ∀ y ∈ closedBall x r, u y ≤ u x := by
  have h' : ∀ᶠ y in 𝓝 x, u y ≤ u x := by
    rw [IsLocalMaxOn, IsMaxFilter, nhdsWithin_eq_nhds.2 (hΩ.mem_nhds hx)] at h; exact h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h'.and (hΩ.mem_nhds hx))
  refine ⟨ε / 2, by positivity, fun y hy => (hball y ?_).2, fun y hy => (hball y ?_).1⟩ <;>
    exact lt_of_le_of_lt (mem_closedBall.1 hy) (by linarith)

/-- **Stability of the subsolution inequality.** -/
theorem sub_of_approx {u : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hu : ContinuousOn u Ω) (U : ℕ → ℝ × ℝ → ℝ) (hUc : ∀ j, ContinuousOn (U j) Ω)
    (hconv : ∀ z r, closedBall z r ⊆ Ω → ∀ ε > 0, ∀ᶠ j in atTop,
      ∀ y ∈ closedBall z r, |U j y - u y| < ε)
    (Hr : ℝ × ℝ → ℝ → ℝ)
    (happrox : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ψ → ∀ z r, 0 < r → closedBall z r ⊆ Ω →
      ∀ zs : ℕ → ℝ × ℝ, Tendsto zs atTop (𝓝 z) →
      (∀ᶠ j in atTop, zs j ∈ ball z r ∧
        ∀ y ∈ closedBall z r, U j y - ψ y ≤ U j (zs j) - ψ (zs j)) →
      fderiv ℝ ψ z (1, 0) ≤ Hr z (fderiv ℝ ψ z (0, 1))) :
    IsViscositySubsolution (fun z _ D => D (1, 0) - Hr z (D (0, 1))) Ω u := by
  refine ⟨hu.upperSemicontinuousOn, fun x hx φ hφ hmax => ?_⟩
  obtain ⟨r, hr, hsub, hle⟩ := exists_closedBall_of_isLocalMaxOn hΩ hx hmax
  set ψ := fun z => φ z + quart x z with hψ
  have hψc : ContDiff ℝ 1 ψ := hφ.add (contDiff_quart x)
  have hdψ : fderiv ℝ ψ x = fderiv ℝ φ x := by
    have := ((hφ.differentiable one_ne_zero) x).hasFDerivAt.add (hasFDerivAt_quart x)
    rw [add_zero] at this
    exact this.fderiv
  have hK : IsCompact (closedBall x r) := isCompact_closedBall x r
  have hne : (closedBall x r).Nonempty := ⟨x, mem_closedBall_self hr.le⟩
  have hcont : ∀ j, ContinuousOn (fun y => U j y - ψ y) (closedBall x r) := fun j =>
    ((hUc j).mono hsub).sub (hψc.continuous.continuousOn)
  choose zs hzs hmaxj using fun j => hK.exists_isMaxOn hne (hcont j)
  have htend : Tendsto zs atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (eventually_atTop.1 (hconv x r hsub (ε ^ 4 / 4) (by positivity)))
    refine ⟨N, fun j hj => ?_⟩
    have h1 := hN j hj (zs j) (hzs j)
    have h2 := hN j hj x (mem_closedBall_self hr.le)
    have h3 : U j x - ψ x ≤ U j (zs j) - ψ (zs j) := hmaxj j (mem_closedBall_self hr.le)
    have h4 := hle (zs j) (hzs j)
    have h5 : ψ x = φ x := by simp [hψ, quart_self]
    have hq : quart x (zs j) < ε ^ 4 := by
      simp only [hψ] at h3 h5
      have := abs_lt.1 h1; have := abs_lt.1 h2
      have : (u (zs j) - φ (zs j)) ≤ u x - φ x := h4
      nlinarith [pow_pos hε 4]
    exact dist_lt_of_quart_lt hε hq
  have hev : ∀ᶠ j in atTop, zs j ∈ ball x r ∧
      ∀ y ∈ closedBall x r, U j y - ψ y ≤ U j (zs j) - ψ (zs j) :=
    (htend.eventually (isOpen_ball.mem_nhds (mem_ball_self hr))).mono fun j hj =>
      ⟨hj, fun y hy => hmaxj j hy⟩
  have := happrox ψ hψc x r hr hsub zs htend hev
  rw [hdψ] at this
  simp only
  linarith

theorem exists_closedBall_of_isLocalMinOn {u : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {x : ℝ × ℝ} (hx : x ∈ Ω) (h : IsLocalMinOn u Ω x) :
    ∃ r > 0, closedBall x r ⊆ Ω ∧ ∀ y ∈ closedBall x r, u x ≤ u y := by
  have h' : ∀ᶠ y in 𝓝 x, u x ≤ u y := by
    rw [IsLocalMinOn, IsMinFilter, nhdsWithin_eq_nhds.2 (hΩ.mem_nhds hx)] at h; exact h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h'.and (hΩ.mem_nhds hx))
  refine ⟨ε / 2, by positivity, fun y hy => (hball y ?_).2, fun y hy => (hball y ?_).1⟩ <;>
    exact lt_of_le_of_lt (mem_closedBall.1 hy) (by linarith)

/-- **Stability of the supersolution inequality.** -/
theorem super_of_approx {u : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hu : ContinuousOn u Ω) (U : ℕ → ℝ × ℝ → ℝ) (hUc : ∀ j, ContinuousOn (U j) Ω)
    (hconv : ∀ z r, closedBall z r ⊆ Ω → ∀ ε > 0, ∀ᶠ j in atTop,
      ∀ y ∈ closedBall z r, |U j y - u y| < ε)
    (Hr : ℝ × ℝ → ℝ → ℝ)
    (happrox : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ψ → ∀ z r, 0 < r → closedBall z r ⊆ Ω →
      ∀ zs : ℕ → ℝ × ℝ, Tendsto zs atTop (𝓝 z) →
      (∀ᶠ j in atTop, zs j ∈ ball z r ∧
        ∀ y ∈ closedBall z r, U j (zs j) - ψ (zs j) ≤ U j y - ψ y) →
      Hr z (fderiv ℝ ψ z (0, 1)) ≤ fderiv ℝ ψ z (1, 0)) :
    IsViscositySupersolution (fun z _ D => D (1, 0) - Hr z (D (0, 1))) Ω u := by
  refine ⟨hu.lowerSemicontinuousOn, fun x hx φ hφ hmin => ?_⟩
  obtain ⟨r, hr, hsub, hle⟩ := exists_closedBall_of_isLocalMinOn hΩ hx hmin
  set ψ := fun z => φ z - quart x z with hψ
  have hψc : ContDiff ℝ 1 ψ := hφ.sub (contDiff_quart x)
  have hdψ : fderiv ℝ ψ x = fderiv ℝ φ x := by
    have := ((hφ.differentiable one_ne_zero) x).hasFDerivAt.sub (hasFDerivAt_quart x)
    rw [sub_zero] at this
    exact this.fderiv
  have hK : IsCompact (closedBall x r) := isCompact_closedBall x r
  have hne : (closedBall x r).Nonempty := ⟨x, mem_closedBall_self hr.le⟩
  have hcont : ∀ j, ContinuousOn (fun y => U j y - ψ y) (closedBall x r) := fun j =>
    ((hUc j).mono hsub).sub (hψc.continuous.continuousOn)
  choose zs hzs hminj using fun j => hK.exists_isMinOn hne (hcont j)
  have htend : Tendsto zs atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (eventually_atTop.1 (hconv x r hsub (ε ^ 4 / 4) (by positivity)))
    refine ⟨N, fun j hj => ?_⟩
    have h1 := hN j hj (zs j) (hzs j)
    have h2 := hN j hj x (mem_closedBall_self hr.le)
    have h3 : U j (zs j) - ψ (zs j) ≤ U j x - ψ x := hminj j (mem_closedBall_self hr.le)
    have h4 := hle (zs j) (hzs j)
    have h5 : ψ x = φ x := by simp [hψ, quart_self]
    have hq : quart x (zs j) < ε ^ 4 := by
      simp only [hψ] at h3 h5
      have := abs_lt.1 h1; have := abs_lt.1 h2
      have : u x - φ x ≤ u (zs j) - φ (zs j) := h4
      nlinarith [pow_pos hε 4]
    exact dist_lt_of_quart_lt hε hq
  have hev : ∀ᶠ j in atTop, zs j ∈ ball x r ∧
      ∀ y ∈ closedBall x r, U j (zs j) - ψ (zs j) ≤ U j y - ψ y :=
    (htend.eventually (isOpen_ball.mem_nhds (mem_ball_self hr))).mono fun j hj =>
      ⟨hj, fun y hy => hminj j hy⟩
  have := happrox ψ hψc x r hr hsub zs htend hev
  rw [hdψ] at this
  simp only
  linarith

end Stability

end WantedExt.Biology.HamiltonJacobiLimitWanted
