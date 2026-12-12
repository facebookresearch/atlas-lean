/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import MathlibExt.Probability.Statistics.PrincipalScoreProjection
import Mathlib.Tactic.Ring

/-!
# Principal-component pseudo-exposures for time-varying effects

The functional linear model acts on real square-integrable trajectories. Principal component
scores are taken **after centering**. When the retained directions are orthonormal, the omitted
trajectory is orthogonal to each of them. Its pairing with the effect curve need not vanish.

This file concerns the population identities, not the fit or sampling distribution of an estimator.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InnerProductSpace Matrix
open scoped InnerProductSpace

namespace MendelianRandomization.TimeVarying

/-- Real square-integrable trajectories on `[0,T]`, identified up to equality almost everywhere
for restricted Lebesgue measure. For `T ≤ 0` that measure is zero.

Sources: H. Tian, A. Patel and S. Burgess, https://doi.org/10.1002/sim.10222, §§2–3.2.1. -/
noncomputable abbrev ExposureCurve (T : ℝ) : Type := Lp ℝ 2 (volume.restrict (Set.Icc 0 T))

variable {T : ℝ} {K L : Type*}

/-- Given a trajectory `x`, a mean curve `m`, and retained directions `φ k`, the pseudo-exposure
of the individual on axis `k` is `∫₀ᵀ φₖ(t)(x(t) - m(t)) dt`. All curves lie in real `L²[0,T]`.
Choosing orthonormal covariance eigenfunctions gives the functional principal component scores;
the coordinate itself is defined for any direction.

Sources: H. Tian, A. Patel and S. Burgess, https://doi.org/10.1002/sim.10222, (4)–(5), §3.2.1. -/
noncomputable def pseudoExposure (φ : K → ExposureCurve T) (m x : ExposureCurve T) (k : K) : ℝ :=
  ⟪φ k, x - m⟫_ℝ

/-- For real square-integrable `φ k`, mean `m`, and trajectory `x` on `[0,T]`, the score is the
Lebesgue integral of the loading times the pointwise centered trajectory.

Sources: H. Tian, A. Patel and S. Burgess, https://doi.org/10.1002/sim.10222, §3.2.1. -/
theorem pseudoExposure_eq_integral (φ : K → ExposureCurve T) (m x : ExposureCurve T) (k : K) :
    pseudoExposure φ m x k = ∫ t in Set.Icc 0 T, φ k t * (x t - m t) := by
  rw [pseudoExposure, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub x m] with t ht
  rw [Real.inner_apply, ht, Pi.sub_apply]

/-- For a Borel probability law on real `L²[0,T]` with finite second moment, center the curves at
its mean. If `φ` is orthonormal and its `i`-th function is a centered covariance eigenfunction
with eigenvalue `eig`, the mean product of pseudo-exposures `i,j` is `eig` on the diagonal and
zero off it. No assumption of independence of the scores is needed.

Sources: H. Tian, A. Patel and S. Burgess, https://doi.org/10.1002/sim.10222, §3.2.1. -/
theorem pseudoExposure_secondMoment [DecidableEq K] [MeasurableSpace (ExposureCurve T)]
    [BorelSpace (ExposureCurve T)] {P : Measure (ExposureCurve T)}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) {φ : K → ExposureCurve T}
    (hφ : Orthonormal ℝ φ) (i j : K) {eig : ℝ}
    (hi : continuousLinearMapOfBilin (covarianceBilin P) (φ i) = eig • φ i) :
    let m := ∫ x, x ∂P
    (∫ x, pseudoExposure φ m x i * pseudoExposure φ m x j ∂P) =
      if i = j then eig else 0 :=
  MathlibExt.Probability.Statistics.PCA.centeredScoreMoment_eq_eigenvalue hP hφ i j hi

/-- For finite retained directions `φ` and `m,x ∈ L²[0,T]`, the omitted part of `x` is its
centered trajectory minus the sum of the directions weighted by their individual scores.

Sources: H. Tian, A. Patel and S. Burgess, https://doi.org/10.1002/sim.10222, (4), §3.2.1. -/
noncomputable def omittedTrajectory [Fintype K] (φ : K → ExposureCurve T)
    (m x : ExposureCurve T) : ExposureCurve T :=
  x - m - ∑ k, pseudoExposure φ m x k • φ k

/-- For finitely many orthonormal `L²[0,T]` directions, any trajectory and mean curve, the
omitted part of the trajectory is orthogonal to every retained direction.

Sources: derived here from the orthonormal expansion in H. Tian, A. Patel and S. Burgess,
https://doi.org/10.1002/sim.10222, §3.2.1. -/
theorem inner_omittedTrajectory [Fintype K] {φ : K → ExposureCurve T} (hφ : Orthonormal ℝ φ)
    (m x : ExposureCurve T) (k : K) : ⟪φ k, omittedTrajectory φ m x⟫_ℝ = 0 := by
  rw [omittedTrajectory, inner_sub_right, hφ.inner_right_fintype, pseudoExposure, sub_self]

/-- With real intercept `a`, confounder/error contribution `u`, and square-integrable effect `β`
and exposure `x` on `[0,T]`, the structural outcome is `a + ∫₀ᵀ β(t)x(t) dt + u`.

Sources: H. Tian, A. Patel and S. Burgess, https://doi.org/10.1002/sim.10222, (1). -/
noncomputable def structuralOutcome (a u : ℝ) (β x : ExposureCurve T) : ℝ :=
  a + ⟪β, x⟫_ℝ + u

/-- At a fixed intercept and fixed disturbance, shifting any square-integrable trajectory by a
square-integrable curve `d` changes its structural outcome by `∫₀ᵀ β(t)d(t) dt`.

Sources: H. Tian, A. Patel and S. Burgess, https://doi.org/10.1002/sim.10222, (1)–(2);
the individual contrast follows directly from the common additive disturbance. -/
theorem structuralOutcome_shift (a u : ℝ) (β x d : ExposureCurve T) :
    structuralOutcome a u β (x + d) - structuralOutcome a u β x =
      ∫ t in Set.Icc 0 T, β t * d t := by
  simp only [structuralOutcome, inner_add_right]
  rw [show (∫ t in Set.Icc 0 T, β t * d t) = ⟪β, d⟫_ℝ by
    simp only [L2.inner_def, Real.inner_apply]]
  ring

/-- For finitely many real `L²[0,T]` directions, mean `m`, trajectory `x`, effect `β`, intercept
`a` and disturbance `u`, the score model has intercept `a + ⟨β,m⟩`, coefficients `⟨β,φ k⟩`, and
error `⟨β,e⟩ + u`, where `e` is the omitted trajectory. No small-error or IV assumption is used.

Sources: H. Tian, A. Patel and S. Burgess, https://doi.org/10.1002/sim.10222, (4)–(5). -/
theorem structuralOutcome_eq_scoreModel [Fintype K] (φ : K → ExposureCurve T)
    (a u : ℝ) (β m x : ExposureCurve T) :
    structuralOutcome a u β x = (a + ⟪β, m⟫_ℝ) +
      (∑ k, pseudoExposure φ m x k * ⟪β, φ k⟫_ℝ) + (⟪β, omittedTrajectory φ m x⟫_ℝ + u) := by
  simp only [structuralOutcome, omittedTrajectory, inner_sub_right, inner_sum,
    real_inner_smul_right]
  ring

/-- For a square-integrable effect `β` and an instrument association curve `α` constant at `c`
almost everywhere on `[0,T]`, a summary outcome association `θ = ⟨β,α⟩ + ε` obeys
`θ = c ∫₀ᵀ β(t) dt + ε`. Thus its signal uses only the cumulative effect; `c` may be zero.

Sources: H. Tian, A. Patel and S. Burgess, https://doi.org/10.1002/sim.10222, (3) and §2. -/
theorem summaryAssociation_eq_cumulative {β α : ExposureCurve T} {θ ε c : ℝ}
    (hα : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), α t = c) (hθ : θ = ⟪β, α⟫_ℝ + ε) :
    θ = c * (∫ t in Set.Icc 0 T, β t) + ε := by
  rw [hθ, L2.inner_def, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [hα] with t ht
  rw [Real.inner_apply, ht, mul_comm]

/-- If an instrument association curve on `[0,T]` is `∑ k, a k • φ k + r` (a finite sum of
square-integrable curves) and `θ = ⟨β,α⟩ + ε` for square-integrable `β`, its summary association
is the sum of the score effects weighted by `a k`, plus `⟨β,r⟩ + ε`. In particular there is no
omitted-curve term when the instrument association lies exactly in the retained expansion.

Sources: derived here by substituting (11), with its remainder, into (3) of H. Tian, A. Patel
and S. Burgess, https://doi.org/10.1002/sim.10222. -/
theorem summaryAssociation_eq_projected [Fintype K] (φ : K → ExposureCurve T) (a : K → ℝ)
    {β α r : ExposureCurve T} {θ ε : ℝ} (hα : α = (∑ k, a k • φ k) + r)
    (hθ : θ = ⟪β, α⟫_ℝ + ε) :
    θ = (∑ k, a k * ⟪β, φ k⟫_ℝ) + (⟪β, r⟫_ℝ + ε) := by
  simp only [hθ, hα, inner_add_right, inner_sum, real_inner_smul_right, add_assoc]

/-- For finitely many orthonormal loading curves in `L²[0,T]`, the curve reconstructed from any
coefficient vector `c` has those coefficients. Adding any `L²` perturbation `d` orthogonal to
every retained direction gives the same coefficients: the formula supplies a solution, not a
unique inverse on the full curve space.

Sources: H. Tian, A. Patel and S. Burgess, https://doi.org/10.1002/sim.10222, (8), §3.2.3. -/
theorem effectCoordinates_reconstruction [Fintype K] {φ : K → ExposureCurve T}
    (hφ : Orthonormal ℝ φ) (c : K → ℝ) {d : ExposureCurve T} (hd : ∀ k, ⟪φ k, d⟫_ℝ = 0)
    (k : K) : ⟪φ k, (∑ l, c l • φ l) + d⟫_ℝ = c k := by
  rw [inner_add_right, hφ.inner_right_fintype, hd, add_zero]

/-- For finitely many retained loadings `φ` and finitely many proposed effect basis functions `b`
on `[0,T]`, let `Bₖₗ = ⟨φ k,b l⟩`. For any basis coefficients `γ` and scores `ξ`, the linear
predictor of the effect `∑ l, γ l • b l` equals `γᵀ(Bᵀξ)`. The identity needs neither
orthonormality nor full rank; it does not imply that `γ` is identifiable.

Sources: H. Tian, A. Patel and S. Burgess, https://doi.org/10.1002/sim.10222, (9)–(10). -/
theorem scorePredictor_eq_transformed [Fintype K] [Fintype L] (φ : K → ExposureCurve T)
    (b : L → ExposureCurve T) (γ : L → ℝ) (ξ : K → ℝ) :
    let B : Matrix K L ℝ := Matrix.of fun k l => ⟪φ k, b l⟫_ℝ
    (∑ k, ξ k * ⟪φ k, ∑ l, γ l • b l⟫_ℝ) = γ ⬝ᵥ Bᵀ *ᵥ ξ := by
  dsimp only
  rw [Matrix.dotProduct_transpose_mulVec]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, inner_sum, real_inner_smul_right]
  simp_rw [mul_comm (γ _) _]

/-- At a fixed time let `v k` be the loading values, `ξ k` the scores, `m` the mean and `e` the
omitted exposure. On a probability space with square-integrable instrument `Z`, scores and `e`,
the instrument slope for `m + ∑ k, v k * ξ k + e` is the sum of the score slopes weighted by
`v k`, plus the slope of `e`. The sum is finite. At zero instrument variance both sides are zero
by total division; a regression interpretation requires positive variance.

Sources: H. Tian, A. Patel and S. Burgess, https://doi.org/10.1002/sim.10222, (4), (11);
the remainder is retained here so the identity is exact. -/
theorem instrumentSlope_eq_scoreSlopes [Fintype K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z e : Ω → ℝ} {ξ : K → Ω → ℝ}
    (hZ : MemLp Z 2 P) (he : MemLp e 2 P) (hξ : ∀ k, MemLp (ξ k) 2 P) (m : ℝ) (v : K → ℝ) :
    covariance Z (fun ω => m + ((∑ k, v k * ξ k ω) + e ω)) P / variance Z P =
      (∑ k, v k * (covariance Z (ξ k) P / variance Z P)) + covariance Z e P / variance Z P := by
  let s := fun ω => ∑ k, v k * ξ k ω
  have hs : MemLp s 2 P := memLp_finsetSum _ fun k _ => (hξ k).const_mul (v k)
  change covariance Z (fun ω => m + (s + e) ω) P / variance Z P = _
  rw [covariance_const_add_right ((hs.add he).integrable (by simp))]
  rw [covariance_add_right hZ hs he, add_div]
  congr 1
  rw [show covariance Z s P = ∑ k, v k * covariance Z (ξ k) P by
    dsimp only [s]
    rw [covariance_fun_sum_right (fun k => (hξ k).const_mul (v k)) hZ]
    simp only [covariance_const_mul_right]]
  rw [Finset.sum_div]
  simp only [mul_div_assoc]

/-- For a probability law `P`, let `X ω` be the observed real exposure path of each individual,
square-integrable in time on `[0,T]`. Center its `L²` class at `m` and let `ξ k` be its score on
one of finitely many loading curves `φ k`. Fix `t ∈ [0,T]`, and let `e` be the omitted trajectory's
representative evaluated at `t`. Assume the instrument, each score, and `e` are square-integrable
over individuals and the observed value `X ω t` agrees almost surely with
`m(t) + ∑ k, φₖ(t) ξₖ(ω) + e(ω)`. Then the instrument slope of the observed exposure at `t` is
the sum of the loading-weighted score slopes plus the slope of `e`. The fixed-time hypothesis is
explicit: equality of `L²` curves in time does not imply equality of their values at a chosen
time. All slopes are zero by total division if the instrument variance is zero.

Sources: H. Tian, A. Patel and S. Burgess, https://doi.org/10.1002/sim.10222, (4) and (11);
the omitted-trajectory slope is retained here to give an equality. -/
theorem observedInstrumentSlope_eq_pseudoExposureSlopes [Fintype K] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : MemLp Z 2 P)
    (X : Ω → ℝ → ℝ) (hX : ∀ ω, MemLp (X ω) 2 (volume.restrict (Set.Icc 0 T)))
    (m : ExposureCurve T) (φ : K → ExposureCurve T) (t : Set.Icc 0 T) :
    let x := fun ω => (hX ω).toLp (X ω)
    let ξ := fun k ω => pseudoExposure φ m (x ω) k
    let e := fun ω => omittedTrajectory φ m (x ω) t
    (∀ k, MemLp (ξ k) 2 P) → MemLp e 2 P →
    ((fun ω => X ω t) =ᵐ[P] fun ω => m t + ((∑ k, φ k t * ξ k ω) + e ω)) →
    covariance Z (fun ω => X ω t) P / variance Z P =
      (∑ k, φ k t * (covariance Z (ξ k) P / variance Z P)) + covariance Z e P / variance Z P := by
  intro x ξ e hξ he hdecomp
  let model := fun ω => m t + ((∑ k, φ k t * ξ k ω) + e ω)
  have hagree : (fun ω => X ω t) =ᵐ[P] model := hdecomp
  have hcov : covariance Z (fun ω => X ω t) P = covariance Z model P := by
    unfold covariance
    rw [integral_congr_ae hagree]
    apply integral_congr_ae
    filter_upwards [hagree] with ω hω
    rw [hω]
  rw [hcov]
  exact instrumentSlope_eq_scoreSlopes hZ he hξ (m t) (fun k => φ k t)

end MendelianRandomization.TimeVarying
