/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The optimal release ratio of the sterile-insect integrodifference model

K. Kura, D. Khamis, C. El Mouden and M. B. Bonsall model the sterile insect technique on a
habitat `Ω` in discrete generations: the wild density `W_{t+1}` is the dispersal of the
offspring of the wild females that mated fertilely,

`W_{t+1}(x) = ∫_Ω k(x, y) · (1 / (1 + r_t(y) W̄(y) / W_t(y))) · f(W_t(y), y) dy`,

with Ricker growth `f(W, y) = A W e^{-K(y) W}`, dispersal kernel `k`, wild equilibrium `W̄` and
release ratio `r_t`: `r_t W̄` sterile insects are released, so a wild female mates fertilely
with probability `W_t / (W_t + r_t W̄)`.

Minimizing the cost `J(r) = Σ_t ∫_Ω (m_t W_t + n_t r_t W̄ + s_t r_t² W̄²)` over admissible
release ratios, the source derives an adjoint system and shows that the optimal ratio is
`r_t*(x) = (X - 1) W_t(x) / W̄(x)` with `X` the positive root of a cubic.

The habitat here is any measure space, which is all the source's argument uses; its `Ω` is a
bounded subset of `ℝⁿ` with Lebesgue measure.

## Main definitions

* `ricker A K W y`, `matingFraction r W Wbar` and `IsStateSolution`: the growth law, the
  fertile-mating probability and the state equation, with its initial density `W₀`.
* `IsAdmissibleControl`, `cost`, `IsOptimalControl`: the admissible release ratios
  `0 ≤ r_t ≤ r_max`, the objective and its minimizers.
* `IsAdjointSolution`: the adjoint system with the transversality condition `λ_T = 0`, with
  the coefficient of the page — the one that keeps the dependence of the mating fraction on
  `W_t`, which the source's display drops.
* `stationarity`, `cubicCoeffB`, `cubicCoeffD`: the stationarity condition in the release
  ratio and the coefficients of the cubic `X³ + b X² + d = 0` it becomes, with
  `coeffA`, `coeffB`, `coeffC`, `coeffD` the data `A₁`, `B`, `C`, `D` it is built from.

## Main results

* `stationarity_eq_zero_iff_cubic`: with `X = 1 + B r` the stationarity condition is exactly
  the cubic of the source's Eq. (13), with `b = C B / D - 1` and `d = -A₁ B² / D`.
* `strictMonoOn_stationarity`: the stationarity expression is strictly increasing in `r ≥ 0`
  when `A₁ ≥ 0`, so it has at most one zero there — the source's uniqueness argument, which
  works on every `r > -1/B`.
* `matingFraction_mem_Icc`: the fertile-mating probability is a probability.
* `hasDerivAt_matingFraction_mul_ricker`: the derivative of the state integrand in the wild
  density, which is the coefficient of the adjoint system.

The differentiability of the control-to-state map and the necessary conditions are stated in
`WantedExt.Biology.Ecology.SterileInsectIntegrodifferenceWanted`.

## References

* K. Kura, D. Khamis, C. El Mouden and M. B. Bonsall, "Optimal control for disease vector
  management in SIT models: an integrodifference equation approach", *Journal of Mathematical
  Biology* 78 (2019), 1821–1839, <https://doi.org/10.1007/s00285-019-01327-6>, Sections 3–5
  (the state equation (6), the cost (7), the admissible set (8), Theorem 1 with its adjoint
  (11) and characterization (12)–(13), and Theorem 2 with the sensitivity (15)–(17)).
-/

open MeasureTheory Real Set

@[expose] public section

namespace Domains.Biology.Ecology.SterileInsectIntegrodifference

variable {X : Type*} [MeasurableSpace X]

/-- **Ricker growth** `f(W, y) = A W e^{-K(y) W}`: the offspring produced by a wild density
`W` at the site `y`, with intrinsic growth `A` and density feedback `K`.

Source: K. Kura, D. Khamis, C. El Mouden and M. B. Bonsall, *J. Math. Biol.* 78 (2019),
Section 3, the growth function of the state equation. -/
noncomputable def ricker (A : ℝ) (K : X → ℝ) (W : ℝ) (y : X) : ℝ := A * W * exp (-(K y * W))

/-- **Fertile-mating probability** `W / (W + r W̄) = 1 / (1 + r W̄ / W)`: the chance that a wild
female mates with a wild male rather than with one of the `r W̄` released sterile males.

Source: K. Kura, D. Khamis, C. El Mouden and M. B. Bonsall, *J. Math. Biol.* 78 (2019),
Section 3, the mating fraction of the state equation. -/
noncomputable def matingFraction (r W Wbar : ℝ) : ℝ := W / (W + r * Wbar)

/-- **The state equation** of the integrodifference model: the wild density of the next
generation is the dispersal of the offspring of the fertile matings.

Source: K. Kura, D. Khamis, C. El Mouden and M. B. Bonsall, *J. Math. Biol.* 78 (2019),
Section 3, equation (6). -/
def IsStateSolution (μ : Measure X) (Ω : Set X) (k : X → X → ℝ) (A : ℝ) (K Wbar W₀ : X → ℝ)
    (T : ℕ) (r : ℕ → X → ℝ) (W : ℕ → X → ℝ) : Prop :=
  (∀ x ∈ Ω, W 0 x = W₀ x) ∧
    ∀ t < T, ∀ x ∈ Ω,
      W (t + 1) x =
        ∫ y in Ω, k x y * matingFraction (r t y) (W t y) (Wbar y) * ricker A K (W t y) y ∂μ

/-- **Admissible release ratios**: measurable, between `0` and `r_max` on the habitat at every
generation before the horizon.

Source: K. Kura, D. Khamis, C. El Mouden and M. B. Bonsall, *J. Math. Biol.* 78 (2019),
Section 3, the set (8). -/
def IsAdmissibleControl (Ω : Set X) (T : ℕ) (rmax : ℝ) (r : ℕ → X → ℝ) : Prop :=
  (∀ t, Measurable (r t)) ∧ ∀ t < T, ∀ x ∈ Ω, r t x ∈ Icc (0 : ℝ) rmax

/-- **The cost of a release programme** `J(r) = Σ_t ∫_Ω (m_t W_t + n_t r_t W̄ + s_t r_t² W̄²)`:
a linear cost of the wild insects and a quadratic cost of rearing and releasing the sterile
ones.

Source: K. Kura, D. Khamis, C. El Mouden and M. B. Bonsall, *J. Math. Biol.* 78 (2019),
Section 3, the objective (7). -/
noncomputable def cost (μ : Measure X) (Ω : Set X) (T : ℕ) (m n s : ℕ → ℝ) (Wbar : X → ℝ)
    (r : ℕ → X → ℝ) (W : ℕ → X → ℝ) : ℝ :=
  ∑ t ∈ Finset.range T,
    ∫ x in Ω, (m t * W t x + n t * r t x * Wbar x + s t * (r t x) ^ 2 * (Wbar x) ^ 2) ∂μ

/-- **An optimal release programme**: admissible, with its state, and of cost at most that of
every admissible programme.

Source: K. Kura, D. Khamis, C. El Mouden and M. B. Bonsall, *J. Math. Biol.* 78 (2019),
Section 3, the problem (9). -/
def IsOptimalControl (μ : Measure X) (Ω : Set X) (k : X → X → ℝ) (A : ℝ) (K Wbar W₀ : X → ℝ)
    (T : ℕ) (rmax : ℝ) (m n s : ℕ → ℝ) (r : ℕ → X → ℝ) (W : ℕ → X → ℝ) : Prop :=
  IsAdmissibleControl Ω T rmax r ∧ IsStateSolution μ Ω k A K Wbar W₀ T r W ∧
    ∀ q V : ℕ → X → ℝ, IsAdmissibleControl Ω T rmax q →
      IsStateSolution μ Ω k A K Wbar W₀ T q V →
      cost μ Ω T m n s Wbar r W ≤ cost μ Ω T m n s Wbar q V

/-- **The adjoint system** with transversality `λ_T = 0`. Its coefficient is the derivative in
`W` of the whole integrand `W f(W, x) / (W + r W̄)`, which has the term
`f r W̄ / (W + r W̄)²` of the mating fraction beside `W ∂_W f / (W + r W̄)`; the source's
display keeps only the first.

Source: K. Kura, D. Khamis, C. El Mouden and M. B. Bonsall, *J. Math. Biol.* 78 (2019),
Section 3, the adjoint (11); the mating-fraction term is derived here. -/
def IsAdjointSolution (μ : Measure X) (Ω : Set X) (k : X → X → ℝ) (A : ℝ) (K Wbar : X → ℝ)
    (T : ℕ) (m : ℕ → ℝ) (r : ℕ → X → ℝ) (W : ℕ → X → ℝ) (lam : ℕ → X → ℝ) : Prop :=
  (∀ x ∈ Ω, lam T x = 0) ∧
    ∀ t < T, ∀ x ∈ Ω,
      lam t x =
        (W t x * (A * exp (-(K x * W t x)) * (1 - K x * W t x)) / (W t x + r t x * Wbar x) +
            ricker A K (W t x) x * (r t x * Wbar x) / (W t x + r t x * Wbar x) ^ 2) *
          (∫ y in Ω, k y x * lam (t + 1) y ∂μ) + m t

omit [MeasurableSpace X] in
/-- **The derivative of the integrand in the wild density.** The state equation integrates
`W f(W, y) / (W + r W̄)` against the kernel, and its derivative in `W` is

`W ∂_W f / (W + r W̄) + f r W̄ / (W + r W̄)²`,

the coefficient the adjoint system uses. The source's displayed adjoint keeps only the first
term, which is the derivative of `f` times the mating fraction; the second comes from the
dependence of the mating fraction on `W` and is derived here.

Source: K. Kura, D. Khamis, C. El Mouden and M. B. Bonsall, *J. Math. Biol.* 78 (2019),
Section 3, the adjoint (11); the mating-fraction term is derived here and the source does not
prove it. -/
theorem hasDerivAt_matingFraction_mul_ricker (A : ℝ) (K : X → ℝ) (x : X) (r Wbar w : ℝ)
    (hw : w + r * Wbar ≠ 0) :
    HasDerivAt (fun v : ℝ => matingFraction r v Wbar * ricker A K v x)
      (w * (A * exp (-(K x * w)) * (1 - K x * w)) / (w + r * Wbar) +
        ricker A K w x * (r * Wbar) / (w + r * Wbar) ^ 2) w := by
  have hnum : HasDerivAt (fun v : ℝ => v * (A * v * exp (-(K x * v))))
      (2 * (A * w * exp (-(K x * w))) - A * w ^ 2 * (K x * exp (-(K x * w)))) w := by
    have hlin : HasDerivAt (fun v : ℝ => -(K x * v)) (-(K x)) w := by
      simpa [neg_mul] using HasDerivAt.const_mul (-(K x)) (hasDerivAt_id w)
    have hexp : HasDerivAt (fun v : ℝ => exp (-(K x * v)))
        (exp (-(K x * w)) * -(K x)) w := HasDerivAt.exp hlin
    have h2 : HasDerivAt (fun v : ℝ => A * v) A w := by
      simpa using HasDerivAt.const_mul A (hasDerivAt_id w)
    have h4 := (hasDerivAt_id w).mul (h2.mul hexp)
    have hfun : ((id : ℝ → ℝ) * ((fun v : ℝ => A * v) * fun v : ℝ => exp (-(K x * v)))) =
        fun v : ℝ => v * (A * v * exp (-(K x * v))) := by
      funext v
      simp [Pi.mul_apply]
    rw [hfun] at h4
    convert h4 using 1
    simp [Pi.mul_apply]
    ring
  have hden : HasDerivAt (fun v : ℝ => v + r * Wbar) 1 w := by
    simpa using (hasDerivAt_id w).add_const (r * Wbar)
  have hq := hnum.div hden hw
  have hfun : (fun v : ℝ => matingFraction r v Wbar * ricker A K v x) =
      fun v : ℝ => v * (A * v * exp (-(K x * v))) / (v + r * Wbar) := by
    funext v
    rw [matingFraction, ricker]
    ring
  rw [hfun]
  convert hq using 1
  rw [ricker]
  field_simp
  ring

/-- **The stationarity condition in the release ratio**, `-A₁ B / (1 + B r)² + C + D r`, whose
zero characterizes the optimal ratio: `A₁ = f ∫ λ_{t+1} k`, `B = W̄ / W_t`, `C = n_t W̄` and
`D = 2 s_t W̄²`.

Source: K. Kura, D. Khamis, C. El Mouden and M. B. Bonsall, *J. Math. Biol.* 78 (2019),
Appendix, the stationarity equation of the proof of Theorem 1. -/
noncomputable def stationarity (A₁ B C D r : ℝ) : ℝ := -(A₁ * B) / (1 + B * r) ^ 2 + C + D * r

/-- **The quadratic coefficient of the cubic**, `b = C B / D - 1`.

Source: K. Kura, D. Khamis, C. El Mouden and M. B. Bonsall, *J. Math. Biol.* 78 (2019),
Section 3, equation (13). -/
noncomputable def cubicCoeffB (B C D : ℝ) : ℝ := C * B / D - 1

/-- **The constant coefficient of the cubic**, `d = -A₁ B² / D`.

Source: K. Kura, D. Khamis, C. El Mouden and M. B. Bonsall, *J. Math. Biol.* 78 (2019),
Section 3, equation (13), with the factor `B²` the page restores; the source's display drops
it and does not prove this form. -/
noncomputable def cubicCoeffD (A₁ B D : ℝ) : ℝ := -(A₁ * B ^ 2) / D

/-- **The coefficient `A₁ = f(W_t, x) ∫_Ω λ_{t+1}(y) k(y, x) dy`** of the stationarity
condition.

Source: K. Kura, D. Khamis, C. El Mouden and M. B. Bonsall, *J. Math. Biol.* 78 (2019),
Appendix, the proof of Theorem 1. -/
noncomputable def coeffA (μ : Measure X) (Ω : Set X) (k : X → X → ℝ) (A : ℝ) (K : X → ℝ)
    (lam W : ℕ → X → ℝ) (t : ℕ) (x : X) : ℝ :=
  ricker A K (W t x) x * ∫ y in Ω, lam (t + 1) y * k y x ∂μ

/-- **The coefficient `B = W̄(x) / W_t(x)`** of the stationarity condition. -/
noncomputable def coeffB (Wbar : X → ℝ) (W : ℕ → X → ℝ) (t : ℕ) (x : X) : ℝ :=
  Wbar x / W t x

/-- **The coefficient `C = n_t W̄(x)`** of the stationarity condition. -/
noncomputable def coeffC (n : ℕ → ℝ) (Wbar : X → ℝ) (t : ℕ) (x : X) : ℝ := n t * Wbar x

/-- **The coefficient `D = 2 s_t W̄(x)²`** of the stationarity condition. -/
noncomputable def coeffD (s : ℕ → ℝ) (Wbar : X → ℝ) (t : ℕ) (x : X) : ℝ :=
  2 * s t * (Wbar x) ^ 2

/-- **The fertile-mating probability is a probability** when the densities are nonnegative and
the wild density is positive. -/
theorem matingFraction_mem_Icc {r W Wbar : ℝ} (hW : 0 < W) (hr : 0 ≤ r) (hWbar : 0 ≤ Wbar) :
    matingFraction r W Wbar ∈ Icc (0 : ℝ) 1 := by
  have hden : 0 < W + r * Wbar := by positivity
  constructor
  · exact div_nonneg hW.le hden.le
  · rw [matingFraction, div_le_one hden]
    nlinarith

/-- **The stationarity condition is the cubic.** Substituting `X = 1 + B r` turns
`-A₁ B / (1 + B r)² + C + D r = 0` into `X³ + b X² + d = 0` with `b = C B / D - 1` and
`d = -A₁ B² / D`.

Source: K. Kura, D. Khamis, C. El Mouden and M. B. Bonsall, *J. Math. Biol.* 78 (2019),
Section 3, equations (12)–(13) and the Appendix; the substitution is carried out here. -/
theorem stationarity_eq_zero_iff_cubic {A₁ B C D r : ℝ} (hB : B ≠ 0) (hD : D ≠ 0)
    (hX : 1 + B * r ≠ 0) :
    stationarity A₁ B C D r = 0 ↔
      (1 + B * r) ^ 3 + cubicCoeffB B C D * (1 + B * r) ^ 2 + cubicCoeffD A₁ B D = 0 := by
  have hX2 : (1 + B * r) ^ 2 ≠ 0 := pow_ne_zero 2 hX
  have hid1 : stationarity A₁ B C D r =
      ((1 + B * r) ^ 2 * (C + D * r) - A₁ * B) / (1 + B * r) ^ 2 := by
    rw [stationarity]
    field_simp
    ring
  have hid2 : (1 + B * r) ^ 3 + cubicCoeffB B C D * (1 + B * r) ^ 2 + cubicCoeffD A₁ B D =
      B / D * ((1 + B * r) ^ 2 * (C + D * r) - A₁ * B) := by
    rw [cubicCoeffB, cubicCoeffD]
    field_simp
    ring
  rw [hid1, hid2, div_eq_zero_iff, mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact Or.inr h
    · exact absurd h hX2
  · rintro (h | h)
    · exact absurd h (div_ne_zero hB hD)
    · exact Or.inl h

/-- **The stationarity condition is strictly increasing in the release ratio.** For `A₁ ≥ 0`,
`B > 0` and `D > 0` the expression increases on `[0, ∞)`, so it has at most one zero there:
the stationary point of the source's Appendix is unique.

Source: K. Kura, D. Khamis, C. El Mouden and M. B. Bonsall, *J. Math. Biol.* 78 (2019),
Section 3 ("its derivative is positive for all time, which implies precisely one real
root"). -/
theorem strictMonoOn_stationarity {A₁ B C D : ℝ} (hA : 0 ≤ A₁) (hB : 0 < B) (hD : 0 < D) :
    StrictMonoOn (stationarity A₁ B C D) (Ici 0) := by
  intro u hu v hv huv
  have hu0 : (0 : ℝ) ≤ u := hu
  have hv0 : (0 : ℝ) ≤ v := hv
  have hXu : 0 < 1 + B * u := by positivity
  have hXv : 0 < 1 + B * v := by positivity
  have hBuv : 0 < B * (v - u) := mul_pos hB (sub_pos.2 huv)
  have hsq : (1 + B * u) ^ 2 ≤ (1 + B * v) ^ 2 := by nlinarith [hBuv, hu0, hv0, hB.le]
  have hfrac : -(A₁ * B) / (1 + B * u) ^ 2 ≤ -(A₁ * B) / (1 + B * v) ^ 2 := by
    have hkey : -(A₁ * B) / (1 + B * v) ^ 2 - -(A₁ * B) / (1 + B * u) ^ 2 =
        A₁ * B * ((1 + B * v) ^ 2 - (1 + B * u) ^ 2) /
          ((1 + B * u) ^ 2 * (1 + B * v) ^ 2) := by
      field_simp
      ring
    have hnum : 0 ≤ A₁ * B * ((1 + B * v) ^ 2 - (1 + B * u) ^ 2) :=
      mul_nonneg (mul_nonneg hA hB.le) (by linarith)
    have hden : 0 < (1 + B * u) ^ 2 * (1 + B * v) ^ 2 := by positivity
    have : 0 ≤ -(A₁ * B) / (1 + B * v) ^ 2 - -(A₁ * B) / (1 + B * u) ^ 2 := by
      rw [hkey]; exact div_nonneg hnum hden.le
    linarith
  have hlin : D * u < D * v := by nlinarith
  simp only [stationarity]
  linarith

end Domains.Biology.Ecology.SterileInsectIntegrodifference
