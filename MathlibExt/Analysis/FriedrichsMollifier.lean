/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Order
public import MathlibExt.Analysis.PDE.PoissonDirichlet

import Mathlib.Analysis.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The standard Friedrichs mollifier on Euclidean space

The standard Friedrichs mollifier on `ℝⁿ` is `η x = C * exp (-1 / (1 - ‖x‖ ^ 2))` on the open
unit ball and `0` outside it, with the constant `C > 0` that makes its integral `1`. This module
defines its rescalings `η_ε`, the shrunk domains `U_ε` and the mollification of a function, and
proves that `η` and every `η_ε` are test functions, that each `η_ε` is nonnegative, supported in
the closed ball of radius `ε` and of integral `1`, that the mollifications of a continuous function
converge to it pointwise as `ε → 0⁺`, and that on `U_ε` the mollification is the integral of
`η_ε y * u (x - y)` over the ball of radius `ε`.

## Main declarations

* `friedrichsMollifierAnyDim`: the mollifier with these properties, in every dimension `n`, with
  the mollification identity for every set `U` and every function `u`.
* `friedrichsMollifier`: the same kernel for `n ≥ 1`, with the identity stated for open sets and
  locally integrable functions.

## Implementation notes

The kernel is `x ↦ C * expNegInvGlue (1 - ‖x‖ ^ 2)`, smooth as a composition of smooth maps. The
pointwise convergence is Mathlib's `convolution_tendsto_right`, applied to the nonnegative kernels
`η_ε` of integral `1`, whose supports shrink to `0`. The mollification identity needs neither an
open set nor local integrability: for `x ∈ U_ε` the open ball of radius `ε` around `x` lies in
`U`, so the integrand vanishes off `U`, and the measure-preserving map `y ↦ x - y` exchanges the
two integrals, whether or not they converge.
-/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.FriedrichsMollifierWanted

open MeasureTheory Filter Topology
open scoped ContDiff Convolution
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

/-- The rescaled kernel η_ε, defined by η_ε x = (ε ^ n)⁻¹ * η (ε⁻¹ • x). -/
def mollifierRescaled {n : ℕ} (η : E n → ℝ) (ε : ℝ) : E n → ℝ :=
  fun x => (ε ^ n)⁻¹ * η (ε⁻¹ • x)

/-- The shrunk domain U_ε = {x ∈ U : dist (x, ∂U) > ε}, with U_ε = ℝⁿ when U = ℝⁿ. -/
def mollifierDomain {n : ℕ} (U : Set (E n)) (ε : ℝ) : Set (E n) :=
  { x | x ∈ U ∧ (U = Set.univ ∨ ε < Metric.infDist x (frontier U)) }

/-- The ε-mollification u_ε of u on U_ε, u_ε x = ∫ y in U, η_ε (x - y) * u y. -/
def mollification {n : ℕ} (η u : E n → ℝ) (U : Set (E n)) (ε : ℝ) :
    ↥(mollifierDomain U ε) → ℝ :=
  fun x => ∫ y in U, mollifierRescaled η ε (↑x - y) * u y ∂volume

/-! ### The unnormalized profile `x ↦ expNegInvGlue (1 - ‖x‖ ^ 2)` -/

private lemma contDiff_profile (n : ℕ) :
    ContDiff ℝ ∞ fun x : E n => expNegInvGlue (1 - ‖x‖ ^ 2) :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

private lemma profile_eq_zero {n : ℕ} {x : E n} (hx : 1 ≤ ‖x‖) :
    expNegInvGlue (1 - ‖x‖ ^ 2) = 0 :=
  expNegInvGlue.zero_of_nonpos (by nlinarith)

private lemma profile_eq_exp {n : ℕ} {x : E n} (hx : ‖x‖ < 1) :
    expNegInvGlue (1 - ‖x‖ ^ 2) = Real.exp (-1 / (1 - ‖x‖ ^ 2)) := by
  have h : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  simp only [expNegInvGlue, not_le.2 h, ↓reduceIte, neg_div, one_div]

private lemma hasCompactSupport_profile (n : ℕ) :
    HasCompactSupport fun x : E n => expNegInvGlue (1 - ‖x‖ ^ 2) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E n) 1) fun x hx =>
    profile_eq_zero (by rw [mem_closedBall_zero_iff, not_le] at hx; exact hx.le)

private lemma integral_profile_pos (n : ℕ) :
    0 < ∫ x : E n, expNegInvGlue (1 - ‖x‖ ^ 2) :=
  (contDiff_profile n).continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (hasCompactSupport_profile n) (fun x => expNegInvGlue.nonneg _) (x := 0)
    (by simp)

/-! ### Kernels that vanish off the open unit ball -/

private lemma mollifierRescaled_eq_zero {n : ℕ} {η : E n → ℝ}
    (hη : ∀ x : E n, 1 ≤ ‖x‖ → η x = 0) {ε : ℝ} (hε : 0 < ε) {x : E n} (hx : ε ≤ ‖x‖) :
    mollifierRescaled η ε x = 0 := by
  have h : 1 ≤ ‖ε⁻¹ • x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le), le_inv_mul_iff₀ hε, mul_one]
    exact hx
  rw [mollifierRescaled, hη _ h, mul_zero]

private lemma rescaled_properties {n : ℕ} {η : E n → ℝ} (htest : IsTestFunctionOn Set.univ η)
    (hnonneg : ∀ x : E n, 0 ≤ η x) (hzero : ∀ x : E n, 1 ≤ ‖x‖ → η x = 0)
    (hint : ∫ x, η x ∂volume = 1) {ε : ℝ} (hε : 0 < ε) :
    IsTestFunctionOn Set.univ (mollifierRescaled η ε) ∧
      (∀ x : E n, 0 ≤ mollifierRescaled η ε x) ∧
      tsupport (mollifierRescaled η ε) ⊆ Metric.closedBall (0 : E n) ε ∧
      ∫ x, mollifierRescaled η ε x ∂volume = 1 := by
  refine ⟨⟨contDiff_const.mul (htest.1.comp (contDiff_const_smul ε⁻¹)),
      (htest.2.1.comp_smul (inv_ne_zero hε.ne')).mul_left, Set.subset_univ _⟩,
    fun x => mul_nonneg (inv_nonneg.2 (pow_nonneg hε.le n)) (hnonneg _), ?_, ?_⟩
  · refine closure_minimal (Function.support_subset_iff'.2 fun x hx => ?_)
      Metric.isClosed_closedBall
    rw [mem_closedBall_zero_iff, not_le] at hx
    exact mollifierRescaled_eq_zero hzero hε hx.le
  · simp only [mollifierRescaled]
    rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume η hε.le,
      finrank_euclideanSpace_fin, hint, smul_eq_mul, mul_one, inv_mul_cancel₀ (pow_pos hε n).ne']

private lemma tendsto_mollification_univ {n : ℕ} {η : E n → ℝ} (hnonneg : ∀ x : E n, 0 ≤ η x)
    (hzero : ∀ x : E n, 1 ≤ ‖x‖ → η x = 0) (hint : ∫ x, η x ∂volume = 1) {u : E n → ℝ}
    (hu : Continuous u) (x : E n) :
    Tendsto (fun ε : ℝ => mollification η u Set.univ ε ⟨x, Set.mem_univ x, Or.inl rfl⟩)
      (𝓝[>] 0) (𝓝 (u x)) := by
  have key : ∀ ε : ℝ, mollification η u Set.univ ε ⟨x, Set.mem_univ x, Or.inl rfl⟩ =
      (mollifierRescaled η ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x := by
    intro ε
    rw [convolution_lsmul, mollification, setIntegral_univ,
      ← integral_sub_left_eq_self _ volume x]
    simp only [sub_sub_cancel, smul_eq_mul]
  simp only [key]
  refine convolution_tendsto_right ?_ ?_ ?_ (Eventually.of_forall fun _ => hu.aestronglyMeasurable)
    (hu.continuousAt.tendsto.comp tendsto_snd) tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) x
    exact mul_nonneg (inv_nonneg.2 (pow_nonneg hε.le n)) (hnonneg _)
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [mollifierRescaled]
    rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume η hε.le,
      finrank_euclideanSpace_fin, hint, smul_eq_mul, mul_one, inv_mul_cancel₀ (pow_pos hε n).ne']
  · rw [tendsto_smallSets_iff]
    intro t ht
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 ht
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε z hz
    refine hball (mem_ball_zero_iff.2 ?_)
    by_contra h
    exact hz (mollifierRescaled_eq_zero hzero hε.1 (hε.2.le.trans (not_lt.1 h)))

private lemma mem_of_mem_mollifierDomain {n : ℕ} {U : Set (E n)} {ε : ℝ} {x y : E n}
    (hx : x ∈ mollifierDomain U ε) (hxy : ‖x - y‖ < ε) : y ∈ U := by
  rcases hx with ⟨hxU, rfl | hε⟩
  · exact Set.mem_univ y
  · by_contra hy
    obtain ⟨z, hz, hdist⟩ :=
      exists_mem_frontier_infDist_compl_eq_dist hxU fun h => hy (h ▸ Set.mem_univ y)
    have h₁ := Metric.infDist_le_dist_of_mem (x := x) hz
    have h₂ := Metric.infDist_le_dist_of_mem (x := x) (show y ∈ Uᶜ from hy)
    rw [dist_eq_norm] at h₂
    linarith

private lemma mollification_eq_integral_ball {n : ℕ} {η : E n → ℝ}
    (hzero : ∀ x : E n, 1 ≤ ‖x‖ → η x = 0) (U : Set (E n)) (u : E n → ℝ) {ε : ℝ} (hε : 0 < ε)
    (x : ↥(mollifierDomain U ε)) :
    mollification η u U ε x =
      ∫ y in Metric.ball (0 : E n) ε, mollifierRescaled η ε y * u (↑x - y) ∂volume := by
  have h₁ : ∫ y in U, mollifierRescaled η ε (↑x - y) * u y ∂volume =
      ∫ y, mollifierRescaled η ε (↑x - y) * u y ∂volume := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    have h : ε ≤ ‖(x : E n) - y‖ := not_lt.1 fun h => hy (mem_of_mem_mollifierDomain x.2 h)
    rw [mollifierRescaled_eq_zero hzero hε h, zero_mul]
  have h₂ : ∫ y in Metric.ball (0 : E n) ε, mollifierRescaled η ε y * u (↑x - y) ∂volume =
      ∫ y, mollifierRescaled η ε y * u (↑x - y) ∂volume := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    rw [mem_ball_zero_iff, not_lt] at hy
    rw [mollifierRescaled_eq_zero hzero hε hy, zero_mul]
  rw [mollification, h₁, h₂,
    ← integral_sub_left_eq_self (fun y => mollifierRescaled η ε y * u (↑x - y)) volume (x : E n)]
  simp only [sub_sub_cancel]

/-- **Standard Friedrichs mollifier in every dimension.** For every natural number $n$, including
$n = 0$, where $\mathbb{R}^0$ is a single point, this is a function $\eta : \mathbb{R}^n \to
\mathbb{R}$, for the Euclidean norm $|x|$ and the Lebesgue measure, with these properties. It is
smooth ($C^\infty$) with compact support, and for some $C > 0$, $\eta(x) = C \exp(-1/(1 - |x|^2))$
when $|x| < 1$, $\eta(x) = 0$ when $|x| \ge 1$, and $\int_{\mathbb{R}^n} \eta(x)\,dx = 1$. For each
$\varepsilon > 0$, the rescaled kernel $\eta_\varepsilon(x) = \varepsilon^{-n}
\eta(x / \varepsilon)$ is smooth with compact support, nonnegative, supported in the closed ball
$\overline{B}(0, \varepsilon)$, and has integral $1$ over $\mathbb{R}^n$. For every continuous
$u : \mathbb{R}^n \to \mathbb{R}$ and every $x \in \mathbb{R}^n$, $\int_{\mathbb{R}^n}
\eta_\varepsilon(x - y)\, u(y)\,dy \to u(x)$ as $\varepsilon \to 0^+$. For every set
$U \subseteq \mathbb{R}^n$, every function $u : \mathbb{R}^n \to \mathbb{R}$, every
$\varepsilon > 0$ and every $x$ in $U_\varepsilon = \{x \in U : \operatorname{dist}(x, \partial U)
> \varepsilon\}$ (with $U_\varepsilon = \mathbb{R}^n$ when $U = \mathbb{R}^n$),

$$\int_U \eta_\varepsilon(x - y)\, u(y)\,dy = \int_{B(0, \varepsilon)} \eta_\varepsilon(y)\,
u(x - y)\,dy,$$

where the integral of a function that is not integrable is read as $0$.

Source: derived here. -/
def friedrichsMollifierAnyDim (n : ℕ) :
    { η : E n → ℝ //
      IsTestFunctionOn Set.univ η ∧
      (∃ C : ℝ, 0 < C ∧
        (∀ x : E n, ‖x‖ < 1 → η x = C * Real.exp (-1 / (1 - ‖x‖ ^ 2))) ∧
        (∀ x : E n, 1 ≤ ‖x‖ → η x = 0) ∧
        ∫ x, η x ∂volume = 1) ∧
      (∀ ε : ℝ, 0 < ε →
        IsTestFunctionOn Set.univ (mollifierRescaled η ε) ∧
        (∀ x : E n, 0 ≤ mollifierRescaled η ε x) ∧
        tsupport (mollifierRescaled η ε) ⊆ Metric.closedBall (0 : E n) ε ∧
        ∫ x, mollifierRescaled η ε x ∂volume = 1) ∧
      (∀ u : E n → ℝ, ∀ x : E n, Continuous u →
        Tendsto (fun ε : ℝ => mollification η u Set.univ ε ⟨x, Set.mem_univ x, Or.inl rfl⟩)
          (𝓝[>] 0) (𝓝 (u x))) ∧
      (∀ U : Set (E n), ∀ u : E n → ℝ, ∀ ε : ℝ, 0 < ε → ∀ x : ↥(mollifierDomain U ε),
          mollification η u U ε x =
            ∫ y in Metric.ball (0 : E n) ε,
              mollifierRescaled η ε y * u (↑x - y) ∂volume) } :=
  ⟨fun x => (∫ y : E n, expNegInvGlue (1 - ‖y‖ ^ 2))⁻¹ * expNegInvGlue (1 - ‖x‖ ^ 2), by
    have hI := integral_profile_pos n
    have htest : IsTestFunctionOn Set.univ fun x : E n =>
        (∫ y : E n, expNegInvGlue (1 - ‖y‖ ^ 2))⁻¹ * expNegInvGlue (1 - ‖x‖ ^ 2) :=
      ⟨contDiff_const.mul (contDiff_profile n), (hasCompactSupport_profile n).mul_left,
        Set.subset_univ _⟩
    have hnonneg : ∀ x : E n,
        0 ≤ (∫ y : E n, expNegInvGlue (1 - ‖y‖ ^ 2))⁻¹ * expNegInvGlue (1 - ‖x‖ ^ 2) :=
      fun x => mul_nonneg (inv_nonneg.2 hI.le) (expNegInvGlue.nonneg _)
    have hzero : ∀ x : E n, 1 ≤ ‖x‖ →
        (∫ y : E n, expNegInvGlue (1 - ‖y‖ ^ 2))⁻¹ * expNegInvGlue (1 - ‖x‖ ^ 2) = 0 :=
      fun x hx => by rw [profile_eq_zero hx, mul_zero]
    have hint : ∫ x : E n,
        (∫ y : E n, expNegInvGlue (1 - ‖y‖ ^ 2))⁻¹ * expNegInvGlue (1 - ‖x‖ ^ 2) = 1 := by
      rw [integral_const_mul, inv_mul_cancel₀ hI.ne']
    exact ⟨htest, ⟨_, inv_pos.2 hI, fun x hx => by dsimp only; rw [profile_eq_exp hx], hzero, hint⟩,
      fun ε hε => rescaled_properties htest hnonneg hzero hint hε,
      fun u x hu => tendsto_mollification_univ hnonneg hzero hint hu x,
      fun U u ε hε x => mollification_eq_integral_ball hzero U u hε x⟩⟩

-- `hn` is unused: `friedrichsMollifierAnyDim` gives the mollifier in every dimension.
set_option linter.unusedVariables false in
/-- **Standard Friedrichs mollifier on Euclidean space.** For n ≥ 1, the standard
Friedrichs mollifier is a compactly supported smooth radial kernel whose rescalings
form a smooth approximate identity on ℝⁿ.

Define η ∈ C_c^∞(ℝⁿ) by η x = C * exp (-1 / (1 - ‖x‖ ^ 2)) when ‖x‖ < 1 and
η x = 0 when ‖x‖ ≥ 1, where C > 0 is chosen so that the integral of η over ℝⁿ
equals 1. For each ε > 0, the rescaled kernel η_ε x = (ε ^ n)⁻¹ * η (ε⁻¹ • x) is
nonnegative, supported in the closed ball B̄(0, ε), and has integral 1 over ℝⁿ;
each rescaled kernel is itself a test function, and as ε tends to 0 from above
the mollification of a continuous function on ℝⁿ converges pointwise to it.

Given an open set U ⊆ ℝⁿ, set U_ε = {x ∈ U : dist (x, ∂U) > ε} (with U_ε = ℝⁿ
when U = ℝⁿ). For any u ∈ L¹_loc(U), its ε-mollification u_ε : U_ε → ℝ is
u_ε x = ∫ y in U, η_ε (x - y) * u y = ∫ y in B(0, ε), η_ε y * u (x - y).

The bundled subtype records the base kernel together with all of these
properties: the test-function membership of η, the exponential formula, the
normalization, the rescaled-kernel properties for ε > 0, the approximate-identity
limit, and the mollification identity.

Sources: [L. C. Evans, _Partial Differential Equations_, 2nd ed., AMS,
2010](https://doi.org/10.1090/gsm/019), Appendix C.5, pp. 713–714; [H. Brezis,
_Functional Analysis, Sobolev Spaces and Partial Differential Equations_,
Springer, 2011](https://doi.org/10.1007/978-0-387-70914-7), Section 4.4,
pp. 108–110. -/
@[nolint unusedArguments]
def friedrichsMollifier (n : ℕ) (hn : 0 < n) :
    { η : E n → ℝ //
      IsTestFunctionOn Set.univ η ∧
      (∃ C : ℝ, 0 < C ∧
        (∀ x : E n, ‖x‖ < 1 → η x = C * Real.exp (-1 / (1 - ‖x‖ ^ 2))) ∧
        (∀ x : E n, 1 ≤ ‖x‖ → η x = 0) ∧
        ∫ x, η x ∂volume = 1) ∧
      (∀ ε : ℝ, 0 < ε →
        IsTestFunctionOn Set.univ (mollifierRescaled η ε) ∧
        (∀ x : E n, 0 ≤ mollifierRescaled η ε x) ∧
        tsupport (mollifierRescaled η ε) ⊆ Metric.closedBall (0 : E n) ε ∧
        ∫ x, mollifierRescaled η ε x ∂volume = 1) ∧
      (∀ u : E n → ℝ, ∀ x : E n, Continuous u →
        Tendsto (fun ε : ℝ => mollification η u Set.univ ε ⟨x, Set.mem_univ x, Or.inl rfl⟩)
          (𝓝[>] 0) (𝓝 (u x))) ∧
      (∀ U : Set (E n), ∀ u : E n → ℝ, IsOpen U → LocallyIntegrableOn u U →
        ∀ ε : ℝ, 0 < ε → ∀ x : ↥(mollifierDomain U ε),
          mollification η u U ε x =
            ∫ y in Metric.ball (0 : E n) ε,
              mollifierRescaled η ε y * u (↑x - y) ∂volume) } :=
  ⟨(friedrichsMollifierAnyDim n).1, by
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := (friedrichsMollifierAnyDim n).2
    exact ⟨h₁, h₂, h₃, h₄, fun U u _ _ => h₅ U u⟩⟩

end MathlibExt.Analysis.FriedrichsMollifierWanted
