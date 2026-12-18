/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor
import MathlibExt.Analysis.Convex.BrouwerFixedPoint
import MathlibExt.Analysis.ODE.MaximalSolution
import MathlibExt.LinearAlgebra.Matrix.RouthHurwitzFinThree

/-!
# The Hopf bifurcation theorem on `ℝ³`

Let `F(μ, x)` be a one-parameter family of vector fields on `ℝ³`, `C¹` jointly in the parameter
`μ` and the state `x`, whose derivative in `x` is a matrix `J(μ, x)` with `C¹` entries, and let
`e` be a branch of equilibria, `F(μ, e(μ)) = 0`, continuous at `μ₀`. Write the characteristic
polynomial of `J(μ, e(μ))` as `λ³ + Ψ₁(μ) λ² + Ψ₂(μ) λ + Ψ₃(μ)`. If `Ψ₁(μ₀) ≠ 0`, `Ψ₂(μ₀) > 0`
and `Ψ₁(μ₀) Ψ₂(μ₀) = Ψ₃(μ₀)`, the eigenvalues of `J(μ₀, e(μ₀))` are `-Ψ₁(μ₀)` and `±iω₀`,
`ω₀ = √Ψ₂(μ₀)`; if moreover `Ψ₁ Ψ₂ - Ψ₃` has a nonzero derivative at `μ₀`, the pair crosses the
imaginary axis with nonzero speed. Then there are nonconstant periodic solutions, with periods
near `2π / ω₀`, at parameters arbitrarily close to `μ₀`, staying arbitrarily close to `e(μ₀)`.
No condition on the first Lyapunov coefficient is needed, since neither the side of `μ₀` on
which the orbits lie nor their stability is asserted.

## Main results

* `hopf_bifurcation_fin_three`: the Hopf bifurcation theorem on `ℝ³`, with hypotheses on the
  coefficients `Ψ₁, Ψ₂, Ψ₃`.
* `hopf_bifurcation_fin_three_of_root`: the same conclusion for a `C^∞` family whose
  linearization at `μ₀` has the roots `±iω₀` and no other root on the imaginary axis, crossed by
  a root curve `λ` with `Re λ'(μ₀) ≠ 0`; this is the form of
  `MathlibExt.Biology.Dynamics.Repressilator.HopfBifurcationTheorem 3`.

## Implementation notes

The implicit function theorem (`ContDiffAt.implicitFunction`) makes `e` continuously
differentiable near `μ₀` and gives a real root `l(μ)` of the characteristic polynomial near
`-Ψ₁(μ₀)`; the other two roots are `α(μ) ± iω(μ)`, with `α(μ₀) = 0`, `ω(μ₀) = ω₀` and
`α'(μ₀) = -(Ψ₁ Ψ₂ - Ψ₃)'(μ₀) / (2 (Ψ₁(μ₀)² + Ψ₂(μ₀)))`. Cayley–Hamilton gives vectors `u(μ)`,
`v(μ)`, `z(μ)`, continuous in `μ` and independent at `μ₀`, with `J u = α u + ω v`,
`J v = α v - ω u` and `J z = l z` at `e(μ)`. In the coordinates `x = e(μ) + r y` the field becomes
`G(μ, r, y) = ∫₀¹ J(μ, e(μ) + s r y) y ds`, continuous up to `r = 0`, where it is the
linearization. After clamping its arguments it is globally Lipschitz in `y`, so its solutions
exist for all times (`MaximalSolutionWanted.ode_global_exists_of_global_lipschitz`), and
Grönwall's inequality makes them depend continuously on the parameters and the initial state.
The return map `(ζ, μ, T) ↦ y(T) - y(0)` with `y(0) = u(μ) + ζ z(μ)` is, at `r = 0`, given by the
explicit linear flow; it vanishes at `(0, μ₀, 2π / ω₀)` with invertible derivative, which is where
`α'(μ₀) ≠ 0` enters. Brouwer's fixed-point theorem
(`MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint`) then gives a zero for every
small `r > 0`, and uniqueness of solutions makes the solution through it periodic.
-/

public section

open Filter Topology Set Metric Asymptotics Matrix

namespace MathlibExt.Analysis.ODE.HopfBifurcationFinThree



-- The clamp `max a (min b x)` of `x` to `[a, b]`.
private def clampIcc (a b x : ℝ) : ℝ := max a (min b x)

private lemma clampIcc_mem {a b : ℝ} (h : a ≤ b) (x : ℝ) : clampIcc a b x ∈ Icc a b :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

private lemma clampIcc_of_mem {a b x : ℝ} (hx : x ∈ Icc a b) : clampIcc a b x = x := by
  simp [clampIcc, min_eq_right hx.2, max_eq_right hx.1]

private lemma abs_clampIcc_sub_le (a b x y : ℝ) : |clampIcc a b x - clampIcc a b y| ≤ |x - y| := by
  unfold clampIcc
  rw [max_comm a, max_comm a]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  simp

@[fun_prop] private lemma continuous_clampIcc (a b : ℝ) : Continuous (clampIcc a b) := by
  unfold clampIcc; fun_prop

private lemma clampIcc_idem {a b : ℝ} (h : a ≤ b) (x : ℝ) :
    clampIcc a b (clampIcc a b x) = clampIcc a b x :=
  clampIcc_of_mem (clampIcc_mem h x)

-- The coordinatewise clamp of a vector to the closed ball of radius `R` (maximum norm).
private def clampVec (R : ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => clampIcc (-R) R (y i)

private lemma norm_clampVec_le {R : ℝ} (hR : 0 ≤ R) (y : Fin 3 → ℝ) : ‖clampVec R y‖ ≤ R := by
  refine (pi_norm_le_iff_of_nonneg hR).2 fun i => ?_
  rw [Real.norm_eq_abs, abs_le]
  exact clampIcc_mem (by linarith) _

private lemma clampVec_of_norm_le {R : ℝ} {y : Fin 3 → ℝ} (hy : ‖y‖ ≤ R) : clampVec R y = y := by
  funext i
  have : |y i| ≤ R := by rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm y i).trans hy
  exact clampIcc_of_mem (abs_le.1 this)

private lemma dist_clampVec_le (R : ℝ) (y y' : Fin 3 → ℝ) :
    dist (clampVec R y) (clampVec R y') ≤ dist y y' := by
  refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
  rw [Real.dist_eq]
  have h1 := dist_le_pi_dist y y' i
  rw [Real.dist_eq] at h1
  exact (abs_clampIcc_sub_le _ _ _ _).trans h1

@[fun_prop] private lemma continuous_clampVec (R : ℝ) : Continuous (clampVec R) :=
  continuous_pi fun i => (continuous_clampIcc _ _).comp (continuous_apply i)

private lemma clampVec_idem {R : ℝ} (hR : 0 ≤ R) (y : Fin 3 → ℝ) :
    clampVec R (clampVec R y) = clampVec R y :=
  clampVec_of_norm_le (norm_clampVec_le hR y)

private lemma norm_mulVec_le {M : Matrix (Fin 3) (Fin 3) ℝ} {B : ℝ} (hB : ∀ i j, |M i j| ≤ B)
    (y : Fin 3 → ℝ) : ‖M *ᵥ y‖ ≤ 3 * B * ‖y‖ := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have hy : ∀ j, |y j| ≤ ‖y‖ := fun j => by
    rw [← Real.norm_eq_abs]; exact norm_le_pi_norm y j
  rw [Real.norm_eq_abs, mulVec, dotProduct, Fin.sum_univ_three]
  have h0 := abs_mul (M i 0) (y 0)
  have h1 := abs_mul (M i 1) (y 1)
  have h2 := abs_mul (M i 2) (y 2)
  calc |M i 0 * y 0 + M i 1 * y 1 + M i 2 * y 2|
      ≤ |M i 0 * y 0| + |M i 1 * y 1| + |M i 2 * y 2| := abs_add_three _ _ _
    _ ≤ B * ‖y‖ + B * ‖y‖ + B * ‖y‖ := by
        rw [h0, h1, h2]
        gcongr <;> first | exact hB _ _ | exact hy _
    _ = 3 * B * ‖y‖ := by ring

section BlowUp

variable (J : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (e : ℝ → Fin 3 → ℝ) (a b r₀ R : ℝ)

-- The blown-up field `G(k, r, y) = ∫₀¹ J(k, e(k) + s r y) y ds`, with `k`, `r`, `y` and `s`
-- clamped to `[a, b]`, `[0, r₀]`, the ball of radius `R` and `[0, 1]`.
private noncomputable def blowup (k r : ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ∫ s in (0 : ℝ)..1, J (clampIcc a b k)
    (e (clampIcc a b k) + (clampIcc 0 1 s * clampIcc 0 r₀ r) • clampVec R y) *ᵥ clampVec R y

-- The data of the blow-up: on `[a, b]` the branch `e` is continuous and consists of equilibria,
-- the closed tube of radius `r₀ R` about it lies in `U`, and the entries of `J` are bounded by `B`
-- there; on `U`, `J` is the continuous derivative of `F` in the state.
private structure TubeData (F : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) (U : Set (ℝ × (Fin 3 → ℝ))) (B : ℝ) :
    Prop where
  hab : a ≤ b
  hr₀ : 0 < r₀
  hR : 0 < R
  he : ContinuousOn e (Icc a b)
  hF0 : ∀ k ∈ Icc a b, F k (e k) = 0
  hU : ∀ k ∈ Icc a b, ∀ x, ‖x - e k‖ ≤ r₀ * R → (k, x) ∈ U
  hB : ∀ k ∈ Icc a b, ∀ x, ‖x - e k‖ ≤ r₀ * R → ∀ i j, |J k x i j| ≤ B
  hJ : ∀ q ∈ U, HasFDerivAt (F q.1)
    (LinearMap.toContinuousLinearMap (Matrix.toLin' (J q.1 q.2))) q.2
  hJc : ContinuousOn (fun q : ℝ × (Fin 3 → ℝ) => J q.1 q.2) U

variable {J e a b r₀ R}
variable {F : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ} {U : Set (ℝ × (Fin 3 → ℝ))} {B : ℝ}

private lemma TubeData.small (T : TubeData J e a b r₀ R F U B) {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hr : r ∈ Icc 0 r₀) {y : Fin 3 → ℝ} (hy : ‖y‖ ≤ R) : ‖(s * r) • y‖ ≤ r₀ * R := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs.1 hr.1)]
  calc s * r * ‖y‖ ≤ 1 * r₀ * R :=
        mul_le_mul (mul_le_mul hs.2 hr.2 hr.1 zero_le_one) hy (norm_nonneg _)
          (by have := T.hr₀; positivity)
    _ = r₀ * R := by ring

private lemma TubeData.mem (T : TubeData J e a b r₀ R F U B) {k : ℝ} (hk : k ∈ Icc a b) {s r : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc 0 r₀) {y : Fin 3 → ℝ} (hy : ‖y‖ ≤ R) :
    (k, e k + (s * r) • y) ∈ U :=
  T.hU k hk _ (by rw [add_sub_cancel_left]; exact T.small hs hr hy)

private lemma TubeData.continuous (T : TubeData J e a b r₀ R F U B) :
    Continuous (fun p : ℝ × ℝ × (Fin 3 → ℝ) => blowup J e a b r₀ R p.1 p.2.1 p.2.2) := by
  have hR := T.hR.le
  have hP : Continuous fun x : (ℝ × ℝ × (Fin 3 → ℝ)) × ℝ =>
      ((clampIcc a b x.1.1, e (clampIcc a b x.1.1) +
        (clampIcc 0 1 x.2 * clampIcc 0 r₀ x.1.2.1) • clampVec R x.1.2.2) : ℝ × (Fin 3 → ℝ)) := by
    have he' : Continuous fun x : (ℝ × ℝ × (Fin 3 → ℝ)) × ℝ => e (clampIcc a b x.1.1) :=
      T.he.comp_continuous (by fun_prop) fun x => clampIcc_mem T.hab _
    exact (by fun_prop : Continuous fun x : (ℝ × ℝ × (Fin 3 → ℝ)) × ℝ => clampIcc a b x.1.1).prodMk
      (he'.add (by fun_prop))
  have hJP := T.hJc.comp_continuous hP fun x =>
    T.mem (clampIcc_mem T.hab _) (clampIcc_mem zero_le_one _) (clampIcc_mem T.hr₀.le _)
      (norm_clampVec_le hR _)
  have hIg : Continuous (Function.uncurry fun (p : ℝ × ℝ × (Fin 3 → ℝ)) (s : ℝ) =>
      J (clampIcc a b p.1)
        (e (clampIcc a b p.1) + (clampIcc 0 1 s * clampIcc 0 r₀ p.2.1) • clampVec R p.2.2) *ᵥ
          clampVec R p.2.2) :=
    hJP.matrix_mulVec (by fun_prop)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hIg 0 1

-- Along the segment from `e(k)` to `e(k) + r y`, `r G(k, r, y) = F(k, e(k) + r y)`.
private lemma TubeData.smul_integral (T : TubeData J e a b r₀ R F U B) {k : ℝ} (hk : k ∈ Icc a b)
    {r : ℝ} (hr : r ∈ Icc 0 r₀) {y : Fin 3 → ℝ} (hy : ‖y‖ ≤ R) :
    r • (∫ s in (0 : ℝ)..1, J k (e k + (clampIcc 0 1 s * r) • y) *ᵥ y) = F k (e k + r • y) := by
  have hcongr : (∫ s in (0 : ℝ)..1, J k (e k + (clampIcc 0 1 s * r) • y) *ᵥ y) =
      ∫ s in (0 : ℝ)..1, J k (e k + (s * r) • y) *ᵥ y := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    simp only [clampIcc_of_mem hs]
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s => F k (e k + (s * r) • y))
      (r • (J k (e k + (s * r) • y) *ᵥ y)) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have hin : HasDerivAt (fun s : ℝ => e k + (s * r) • y) (r • y) s := by
      have := ((hasDerivAt_id s).mul_const r).smul_const y
      simpa using this.const_add (e k)
    have hF := T.hJ _ (T.mem hk hs hr hy)
    have := hF.comp_hasDerivAt s hin
    simpa [Function.comp_def] using this
  have hint : IntervalIntegrable (fun s => r • (J k (e k + (s * r) • y) *ᵥ y))
      MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    have hpath : ContinuousOn (fun s : ℝ => ((k, e k + (s * r) • y) : ℝ × (Fin 3 → ℝ)))
        (Icc 0 1) := by fun_prop
    have := T.hJc.comp hpath fun s hs => T.mem hk hs hr hy
    have hmv : Continuous fun M : Matrix (Fin 3) (Fin 3) ℝ => r • (M *ᵥ y) :=
      (continuous_id.matrix_mulVec continuous_const).const_smul r
    exact hmv.comp_continuousOn this
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [one_mul, zero_mul, zero_smul, add_zero, T.hF0 k hk, sub_zero] at h
  rw [hcongr, ← intervalIntegral.integral_smul, ← h]

private lemma TubeData.blowup_zero (T : TubeData J e a b r₀ R F U B) {k : ℝ} (hk : k ∈ Icc a b)
    {y : Fin 3 → ℝ} (hy : ‖y‖ ≤ R) : blowup J e a b r₀ R k 0 y = J k (e k) *ᵥ y := by
  simp [blowup, clampIcc_of_mem hk, clampIcc_of_mem (⟨le_rfl, T.hr₀.le⟩ : (0 : ℝ) ∈ Icc 0 r₀),
    clampVec_of_norm_le hy]

private lemma TubeData.smul_blowup (T : TubeData J e a b r₀ R F U B) {k : ℝ} (hk : k ∈ Icc a b)
    {r : ℝ} (hr : r ∈ Icc 0 r₀) {y : Fin 3 → ℝ} (hy : ‖y‖ ≤ R) :
    r • blowup J e a b r₀ R k r y = F k (e k + r • y) := by
  have := T.smul_integral hk hr hy
  simpa [blowup, clampIcc_of_mem hk, clampIcc_of_mem hr, clampVec_of_norm_le hy] using this

private lemma TubeData.B_nonneg (T : TubeData J e a b r₀ R F U B) : 0 ≤ B :=
  (abs_nonneg _).trans (T.hB a ⟨le_rfl, T.hab⟩ (e a) (by
    simp only [sub_self, norm_zero]; have := T.hr₀; have := T.hR; positivity) 0 0)

private lemma TubeData.opNorm_le (T : TubeData J e a b r₀ R F U B) {k : ℝ} (hk : k ∈ Icc a b)
    {x : Fin 3 → ℝ} (hx : ‖x - e k‖ ≤ r₀ * R) :
    ‖LinearMap.toContinuousLinearMap (Matrix.toLin' (J k x))‖ ≤ 3 * B := by
  have := T.B_nonneg
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  simpa using norm_mulVec_le (T.hB k hk x hx) y

private lemma TubeData.lipschitz (T : TubeData J e a b r₀ R F U B) (k r : ℝ) :
    LipschitzWith ⟨3 * B + 1, by have := T.B_nonneg; positivity⟩ (blowup J e a b r₀ R k r) := by
  refine LipschitzWith.of_dist_le_mul fun y y' => ?_
  have hB0 := T.B_nonneg
  have hkh : clampIcc a b k ∈ Icc a b := clampIcc_mem T.hab k
  have hrh : clampIcc 0 r₀ r ∈ Icc 0 r₀ := clampIcc_mem T.hr₀.le r
  have hdy : dist (clampVec R y) (clampVec R y') ≤ dist y y' := dist_clampVec_le R y y'
  have hLe : 3 * B ≤ ((⟨3 * B + 1, by positivity⟩ : NNReal) : ℝ) := by
    change 3 * B ≤ 3 * B + 1; linarith
  have hfin : 3 * B * ‖clampVec R y - clampVec R y'‖ ≤
      ((⟨3 * B + 1, by positivity⟩ : NNReal) : ℝ) * dist y y' := by
    rw [← dist_eq_norm]; exact mul_le_mul hLe hdy dist_nonneg (by positivity)
  generalize hkh' : clampIcc a b k = kh at hkh
  generalize hrh' : clampIcc 0 r₀ r = rh at hrh
  have hGy : ∀ y, blowup J e a b r₀ R k r y =
      ∫ s in (0 : ℝ)..1, J kh (e kh + (clampIcc 0 1 s * rh) • clampVec R y) *ᵥ clampVec R y := by
    intro y; simp only [blowup, hkh', hrh']
  have hyR : ∀ y, ‖clampVec R y‖ ≤ R := norm_clampVec_le T.hR.le
  rcases eq_or_lt_of_le hrh.1 with h0 | hpos
  · have hconst : ∀ y, blowup J e a b r₀ R k r y = J kh (e kh) *ᵥ clampVec R y := by
      intro y
      rw [hGy, ← h0]
      simp
    rw [hconst, hconst, dist_eq_norm, ← Matrix.mulVec_sub]
    have hS0 : ∀ i j, |J kh (e kh) i j| ≤ B :=
      T.hB kh hkh _ (by
        simp only [sub_self, norm_zero]; have := T.hr₀; have := T.hR; positivity)
    exact (norm_mulVec_le hS0 _).trans hfin
  · have hrep : ∀ y, blowup J e a b r₀ R k r y = rh⁻¹ • F kh (e kh + rh • clampVec R y) := by
      intro y
      rw [hGy, ← T.smul_integral hkh hrh (hyR y), smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
    rw [hrep, hrep, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hpos)]
    have hin : ∀ y, e kh + rh • clampVec R y ∈ closedBall (e kh) (r₀ * R) := by
      intro y
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      have := T.small (s := 1) ⟨zero_le_one, le_rfl⟩ hrh (hyR y)
      rwa [one_mul] at this
    have hmv : ‖F kh (e kh + rh • clampVec R y) - F kh (e kh + rh • clampVec R y')‖ ≤
        3 * B * ‖(e kh + rh • clampVec R y) - (e kh + rh • clampVec R y')‖ :=
      (convex_closedBall (e kh) (r₀ * R)).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := F kh) (f' := fun x => LinearMap.toContinuousLinearMap (Matrix.toLin' (J kh x)))
        (fun x hx => (T.hJ _ (T.hU kh hkh x (by rw [← dist_eq_norm]; exact hx))).hasFDerivWithinAt)
        (fun x hx => T.opNorm_le hkh (by rw [← dist_eq_norm]; exact hx)) (hin y') (hin y)
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos hpos] at hmv
    calc rh⁻¹ * ‖F kh (e kh + rh • clampVec R y) - F kh (e kh + rh • clampVec R y')‖
        ≤ rh⁻¹ * (3 * B * (rh * ‖clampVec R y - clampVec R y'‖)) := by gcongr
      _ = 3 * B * ‖clampVec R y - clampVec R y'‖ := by field_simp
      _ ≤ _ := hfin

private lemma TubeData.uniform (T : TubeData J e a b r₀ R F U B) :
    ∀ η > 0, ∃ θ > 0, ∀ k k' r r', |k - k'| < θ → |r - r'| < θ → ∀ y,
      dist (blowup J e a b r₀ R k r y) (blowup J e a b r₀ R k' r' y) < η := by
  intro η hη
  have hBoxc : IsCompact (Icc a b ×ˢ (Icc 0 r₀ ×ˢ closedBall (0 : Fin 3 → ℝ) R)) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  have huc := hBoxc.uniformContinuousOn_of_continuous T.continuous.continuousOn
  obtain ⟨θ, hθ, hθη⟩ := Metric.uniformContinuousOn_iff.1 huc η hη
  refine ⟨θ, hθ, fun k k' r r' hk hr y => ?_⟩
  have hcl : ∀ k r : ℝ, ((clampIcc a b k, clampIcc 0 r₀ r, clampVec R y) : ℝ × ℝ × (Fin 3 → ℝ)) ∈
      Icc a b ×ˢ (Icc 0 r₀ ×ˢ closedBall (0 : Fin 3 → ℝ) R) := fun k r =>
    ⟨clampIcc_mem T.hab _, clampIcc_mem T.hr₀.le _, by
      rw [mem_closedBall, dist_zero_right]; exact norm_clampVec_le T.hR.le _⟩
  have hGcl : ∀ k r, blowup J e a b r₀ R (clampIcc a b k) (clampIcc 0 r₀ r) (clampVec R y) =
      blowup J e a b r₀ R k r y := by
    intro k r
    simp only [blowup, clampIcc_idem T.hab, clampIcc_idem T.hr₀.le, clampVec_idem T.hR.le]
  have hd : dist ((clampIcc a b k, clampIcc 0 r₀ r, clampVec R y) : ℝ × ℝ × (Fin 3 → ℝ))
      (clampIcc a b k', clampIcc 0 r₀ r', clampVec R y) < θ := by
    simp only [Prod.dist_eq, dist_self, Real.dist_eq]
    exact max_lt ((abs_clampIcc_sub_le _ _ _ _).trans_lt hk)
      (max_lt ((abs_clampIcc_sub_le _ _ _ _).trans_lt hr) hθ)
  have := hθη _ (hcl k r) _ (hcl k' r') hd
  simpa only [hGcl] using this

end BlowUp

private lemma exists_tubeData {F : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ}
    {J : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {U : Set (ℝ × (Fin 3 → ℝ))}
    (hU : IsOpen U)
    (hJ : ∀ q ∈ U, HasFDerivAt (F q.1)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (J q.1 q.2))) q.2)
    (hJc : ContinuousOn (fun q : ℝ × (Fin 3 → ℝ) => J q.1 q.2) U)
    {a b : ℝ} (hab : a ≤ b) {e : ℝ → Fin 3 → ℝ} (he : ContinuousOn e (Icc a b))
    (heU : ∀ k ∈ Icc a b, (k, e k) ∈ U) (hF0 : ∀ k ∈ Icc a b, F k (e k) = 0)
    {R : ℝ} (hR : 0 < R) : ∃ r₀ B, TubeData J e a b r₀ R F U B := by
  classical
  have hCc : IsCompact ((fun k => (k, e k)) '' Icc a b) :=
    isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk he)
  have hCU : (fun k => (k, e k)) '' Icc a b ⊆ U := by rintro _ ⟨k, hk, rfl⟩; exact heU k hk
  obtain ⟨ρ₀, hρ₀, hρU⟩ := hCc.exists_cthickening_subset_open hU hCU
  have hSc := hCc.cthickening (r := ρ₀)
  have memS : ∀ k ∈ Icc a b, ∀ x : Fin 3 → ℝ, ‖x - e k‖ ≤ ρ₀ →
      (k, x) ∈ cthickening ρ₀ ((fun k => (k, e k)) '' Icc a b) := by
    intro k hk x hx
    refine mem_cthickening_of_dist_le (k, x) (k, e k) ρ₀ _ ⟨k, hk, rfl⟩ ?_
    rw [Prod.dist_eq, dist_self, dist_eq_norm]
    exact max_le hρ₀.le hx
  have hJS := hJc.mono hρU
  have hbd : ∀ i j, ∃ c, ∀ q ∈ cthickening ρ₀ ((fun k => (k, e k)) '' Icc a b),
      ‖J q.1 q.2 i j‖ ≤ c := by
    intro i j
    have hij : Continuous fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j :=
      (continuous_apply j).comp (continuous_apply i)
    exact hSc.exists_bound_of_continuousOn (f := fun q => J q.1 q.2 i j)
      (hij.comp_continuousOn hJS)
  choose cb hcb using hbd
  refine ⟨ρ₀ / R, ∑ i, ∑ j, |cb i j|, ⟨hab, div_pos hρ₀ hR, hR, he, hF0, ?_, ?_, hJ, hJc⟩⟩
  · intro k hk x hx
    rw [div_mul_cancel₀ _ hR.ne'] at hx
    exact hρU (memS k hk x hx)
  · intro k hk x hx i j
    rw [div_mul_cancel₀ _ hR.ne'] at hx
    have h1 := hcb i j _ (memS k hk x hx)
    rw [Real.norm_eq_abs] at h1
    have h2 : |cb i j| ≤ ∑ i, ∑ j, |cb i j| :=
      (Finset.single_le_sum (f := fun j => |cb i j|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, |cb i j|)
          (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i))
    linarith [le_abs_self (cb i j)]

section Aux


private lemma dist_le_of_solutions {G₁ G₂ : (Fin 3 → ℝ) → Fin 3 → ℝ} {L : NNReal} (hL : 0 < (L : ℝ))
    (hlip : LipschitzWith L G₂) {x₁ x₂ : ℝ → Fin 3 → ℝ}
    (h₁ : ∀ t, HasDerivAt x₁ (G₁ (x₁ t)) t) (h₂ : ∀ t, HasDerivAt x₂ (G₂ (x₂ t)) t)
    {η : ℝ} (hη : ∀ y, dist (G₁ y) (G₂ y) ≤ η) {b : ℝ} {t : ℝ} (ht : t ∈ Icc 0 b) :
    dist (x₁ t) (x₂ t) ≤
      dist (x₁ 0) (x₂ 0) * Real.exp (L * b) + η * ((Real.exp (L * b) - 1) / L) := by
  have hη0 : 0 ≤ η := dist_nonneg.trans (hη 0)
  have h := dist_le_of_approx_trajectories_ODE (v := fun _ => G₂) (K := L) (fun _ => hlip)
    (f := x₁) (f' := fun t => G₁ (x₁ t)) (εf := η) (g := x₂) (g' := fun t => G₂ (x₂ t))
    (εg := 0) (δ := dist (x₁ 0) (x₂ 0)) (a := 0) (b := b)
    (fun t _ => (h₁ t).continuousAt.continuousWithinAt)
    (fun t _ => (h₁ t).hasDerivWithinAt) (fun t _ => hη _)
    (fun t _ => (h₂ t).continuousAt.continuousWithinAt)
    (fun t _ => (h₂ t).hasDerivWithinAt) (fun t _ => by simp) le_rfl t ht
  rw [gronwallBound_of_K_ne_0 hL.ne', add_zero, sub_zero] at h
  refine h.trans ?_
  have hexp : Real.exp (L * t) ≤ Real.exp (L * b) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hL.le)
  have : η / L * (Real.exp (L * t) - 1) ≤ η * ((Real.exp (L * b) - 1) / L) := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    gcongr
  nlinarith [dist_nonneg (x := x₁ 0) (y := x₂ 0)]

variable {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

private lemma hasFDerivAt_smul_of_eq_zero {g : W → ℝ} {L : W →L[ℝ] ℝ} {b : W → V} {p : W}
    (hg : HasFDerivAt g L p) (hg0 : g p = 0) (hb : ContinuousAt b p) :
    HasFDerivAt (fun q => g q • b q) (L.smulRight (b p)) p := by
  refine HasFDerivAt.of_isLittleO ?_
  have h1 : (fun q => g q - g p - L (q - p)) =o[𝓝 p] fun q => ‖q - p‖ :=
    isLittleO_norm_right.2 hg.isLittleO
  have h2 : (fun q => b q) =O[𝓝 p] fun _ => (1 : ℝ) := hb.tendsto.isBigO_one ℝ
  have h3 : (fun q => L (q - p)) =O[𝓝 p] fun q => ‖q - p‖ :=
    isBigO_norm_right.2 (L.isBigO_comp _ _ |>.trans (isBigO_refl _ _))
  have h4 : (fun q => b q - b p) =o[𝓝 p] fun _ => (1 : ℝ) := by
    rw [isLittleO_one_iff]
    exact tendsto_sub_nhds_zero_iff.2 hb.tendsto
  have := (h1.smul_isBigO h2).add (h3.smul_isLittleO h4)
  refine (isLittleO_norm_right.1 ?_)
  refine this.congr' (Eventually.of_forall fun q => ?_) (Eventually.of_forall fun q => ?_)
  · simp only [hg0, ContinuousLinearMap.smulRight_apply, map_sub]
    module
  · simp

private lemma exists_zero_of_hasFDerivAt [FiniteDimensional ℝ W] [FiniteDimensional ℝ V]
    {g : W → V} {L : W →L[ℝ] V} {p : W} (hg : HasFDerivAt g L p) (hg0 : g p = 0)
    (hL : Function.Injective L) (hdim : Module.finrank ℝ W = Module.finrank ℝ V) :
    ∃ ρ₁ > 0, ∃ c > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₁ → ∀ D : W → V, ContinuousOn D (closedBall p ρ) →
      (∀ q ∈ closedBall p ρ, ‖D q - g q‖ ≤ c * ρ) → ∃ q ∈ closedBall p ρ, D q = 0 := by
  set Leq : W ≃ₗ[ℝ] V := LinearMap.linearEquivOfInjective (L : W →ₗ[ℝ] V) hL hdim
  set M : V →L[ℝ] W := LinearMap.toContinuousLinearMap (Leq.symm : V →ₗ[ℝ] W)
  have hML : ∀ x, M (L x) = x := by
    intro x
    have : Leq x = L x := LinearMap.linearEquivOfInjective_apply _ _ _
    simp only [M, LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe, ← this,
      LinearEquiv.symm_apply_apply]
  have hMinj : ∀ y, M y = 0 → y = 0 := by
    intro y hy
    have : Leq.symm y = 0 := hy
    simpa using this
  set m := ‖M‖
  set c : ℝ := 1 / (2 * (m + 1)) with hc
  have hm : 0 ≤ m := norm_nonneg _
  have hcpos : 0 < c := by positivity
  obtain ⟨ε, hε, hεp⟩ := Metric.eventually_nhds_iff.1 (hg.isLittleO.def hcpos)
  refine ⟨ε / 2, by positivity, c, hcpos, fun ρ hρ hρε D hD hDg => ?_⟩
  set Φ : W → W := fun q => q - M (D q)
  have hΦc : ContinuousOn Φ (closedBall p ρ) :=
    continuousOn_id.sub (M.continuous.comp_continuousOn hD)
  have hΦm : MapsTo Φ (closedBall p ρ) (closedBall p ρ) := by
    intro q hq
    rw [mem_closedBall, dist_eq_norm] at hq ⊢
    have hlin : ‖g q - L (q - p)‖ ≤ c * ‖q - p‖ := by
      have := hεp (y := q) (by rw [dist_eq_norm]; linarith)
      simpa [hg0] using this
    have heq : Φ q - p = -M ((D q - g q) + (g q - L (q - p))) := by
      simp only [Φ, map_add, map_sub, hML]
      abel
    rw [heq, norm_neg]
    calc ‖M ((D q - g q) + (g q - L (q - p)))‖ ≤ m * ‖(D q - g q) + (g q - L (q - p))‖ :=
          M.le_opNorm _
      _ ≤ m * (c * ρ + c * ρ) := by
          gcongr
          refine (norm_add_le _ _).trans (add_le_add (hDg q (by rwa [mem_closedBall, dist_eq_norm]))
            (hlin.trans (by gcongr)))
      _ = m / (m + 1) * ρ := by rw [hc]; field_simp; ring
      _ ≤ ρ := by
          have : m / (m + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
          nlinarith
  obtain ⟨q, hq, hΦq⟩ := MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint
    (isCompact_closedBall p ρ) (convex_closedBall p ρ) ⟨p, mem_closedBall_self hρ.le⟩ hΦc hΦm
  refine ⟨q, hq, hMinj _ ?_⟩
  have : q - M (D q) = q := hΦq
  simpa using this


end Aux


-- The solution `e^{tα}(cos(tω) u + sin(tω) v) + e^{tl} ζ z` of the linearization at `k`.
private noncomputable def linSol (α ω l : ℝ → ℝ) (u v z : ℝ → Fin 3 → ℝ) (k ζ t : ℝ) : Fin 3 → ℝ :=
  Real.exp (t * α k) • (Real.cos (t * ω k) • u k + Real.sin (t * ω k) • v k) +
    (Real.exp (t * l k) * ζ) • z k

variable {α ω l : ℝ → ℝ} {u v z : ℝ → Fin 3 → ℝ}

private lemma linSol_zero (k ζ : ℝ) : linSol α ω l u v z k ζ 0 = u k + ζ • z k := by
  simp [linSol]

private lemma linSol_sub (k ζ t : ℝ) : linSol α ω l u v z k ζ t - (u k + ζ • z k) =
    (Real.exp (t * α k) * Real.cos (t * ω k) - 1) • u k +
      (Real.exp (t * α k) * Real.sin (t * ω k)) • v k + (ζ * (Real.exp (t * l k) - 1)) • z k := by
  simp only [linSol]
  module

private lemma hasDerivAt_linSol {A : Matrix (Fin 3) (Fin 3) ℝ} {k : ℝ}
    (hu : A *ᵥ u k = α k • u k + ω k • v k) (hv : A *ᵥ v k = α k • v k - ω k • u k)
    (hz : A *ᵥ z k = l k • z k) (ζ t : ℝ) :
    HasDerivAt (linSol α ω l u v z k ζ) (A *ᵥ linSol α ω l u v z k ζ t) t := by
  have h1 : HasDerivAt (fun t => Real.exp (t * α k)) (Real.exp (t * α k) * α k) t := by
    simpa using ((hasDerivAt_id t).mul_const (α k)).exp
  have h2 : HasDerivAt (fun t => Real.cos (t * ω k)) (-Real.sin (t * ω k) * ω k) t := by
    simpa using ((hasDerivAt_id t).mul_const (ω k)).cos
  have h3 : HasDerivAt (fun t => Real.sin (t * ω k)) (Real.cos (t * ω k) * ω k) t := by
    simpa using ((hasDerivAt_id t).mul_const (ω k)).sin
  have h4 : HasDerivAt (fun t => Real.exp (t * l k) * ζ) (Real.exp (t * l k) * l k * ζ) t := by
    simpa using (((hasDerivAt_id t).mul_const (l k)).exp).mul_const ζ
  have h := (h1.smul ((h2.smul_const (u k)).add (h3.smul_const (v k)))).add (h4.smul_const (z k))
  convert h using 1
  all_goals first
    | (funext s; simp [linSol]; done)
    | (simp only [linSol, mulVec_add, mulVec_smul, hu, hv, hz, Pi.add_apply]; module)

private lemma norm_linSol_le {k ζ t b Ma Ml Mu Mv Mz : ℝ} (hα : |α k| ≤ Ma) (hl : |l k| ≤ Ml)
    (hu : ‖u k‖ ≤ Mu) (hv : ‖v k‖ ≤ Mv) (hz : ‖z k‖ ≤ Mz) (hζ : |ζ| ≤ 1) (ht : t ∈ Icc 0 b) :
    ‖linSol α ω l u v z k ζ t‖ ≤ Real.exp (b * Ma) * (Mu + Mv) + Real.exp (b * Ml) * Mz := by
  have e1 : Real.exp (t * α k) ≤ Real.exp (b * Ma) := by
    refine Real.exp_le_exp.2 ?_
    calc t * α k ≤ t * |α k| := mul_le_mul_of_nonneg_left (le_abs_self _) ht.1
      _ ≤ b * Ma := mul_le_mul ht.2 hα (abs_nonneg _) (ht.1.trans ht.2)
  have e2 : Real.exp (t * l k) ≤ Real.exp (b * Ml) := by
    refine Real.exp_le_exp.2 ?_
    calc t * l k ≤ t * |l k| := mul_le_mul_of_nonneg_left (le_abs_self _) ht.1
      _ ≤ b * Ml := mul_le_mul ht.2 hl (abs_nonneg _) (ht.1.trans ht.2)
  have hMu : 0 ≤ Mu := (norm_nonneg _).trans hu
  have hMv : 0 ≤ Mv := (norm_nonneg _).trans hv
  have hMz : 0 ≤ Mz := (norm_nonneg _).trans hz
  simp only [linSol]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul e1 ?_ (norm_nonneg _) (Real.exp_pos _).le
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)).trans hu
    · rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)).trans hv
  · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (t * l k) * |ζ| * ‖z k‖ ≤ Real.exp (b * Ml) * 1 * Mz := by gcongr
      _ = Real.exp (b * Ml) * Mz := by ring


private lemma hasFDerivAt_ret {k₀ α' ω' : ℝ}
    (hα' : HasDerivAt α α' k₀) (hω' : HasDerivAt ω ω' k₀) (hl : ContinuousAt l k₀)
    (hu : ContinuousAt u k₀) (hv : ContinuousAt v k₀) (hz : ContinuousAt z k₀)
    (hα₀ : α k₀ = 0) (hω₀ : 0 < ω k₀) (hl₀ : l k₀ ≠ 0) (hα'0 : α' ≠ 0)
    (hind : LinearIndependent ℝ ![u k₀, v k₀, z k₀]) :
    ∃ L : ℝ × ℝ × ℝ →L[ℝ] Fin 3 → ℝ, Function.Injective L ∧
      HasFDerivAt (fun q : ℝ × ℝ × ℝ =>
        linSol α ω l u v z q.2.1 q.1 q.2.2 - (u q.2.1 + q.1 • z q.2.1)) L
        (0, k₀, 2 * Real.pi / ω k₀) := by
  have hTω : 2 * Real.pi / ω k₀ * ω k₀ = 2 * Real.pi := by field_simp
  set p : ℝ × ℝ × ℝ := (0, k₀, 2 * Real.pi / ω k₀) with hp
  have hk : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_snd.fst
  have hT : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_snd.snd
  have hαq : HasFDerivAt (fun q : ℝ × ℝ × ℝ => α q.2.1) _ p := hα'.comp_hasFDerivAt p hk
  have hωq : HasFDerivAt (fun q : ℝ × ℝ × ℝ => ω q.2.1) _ p := hω'.comp_hasFDerivAt p hk
  have g1 := (((hT.mul hαq).exp).mul ((hT.mul hωq).cos)).sub_const 1
  have g2 := ((hT.mul hαq).exp).mul ((hT.mul hωq).sin)
  have hcl : ContinuousAt (fun q : ℝ × ℝ × ℝ => Real.exp (q.2.2 * l q.2.1) - 1) p := by
    have : ContinuousAt (fun q : ℝ × ℝ × ℝ => l q.2.1) p :=
      hl.comp (continuous_fst.comp continuous_snd).continuousAt
    exact ((continuous_snd.comp continuous_snd).continuousAt.mul this).rexp.sub continuousAt_const
  have t1 := hasFDerivAt_smul_of_eq_zero g1 (by simp [hp, hα₀, hTω])
    (hu.comp (continuous_fst.comp continuous_snd).continuousAt)
  have t2 := hasFDerivAt_smul_of_eq_zero g2 (by simp [hp, hTω])
    (hv.comp (continuous_fst.comp continuous_snd).continuousAt)
  have g3 := hasFDerivAt_smul_of_eq_zero (V := ℝ) (hasFDerivAt_fst (p := p)) (by simp [hp]) hcl
  have t3 := hasFDerivAt_smul_of_eq_zero g3 (by simp [hp])
    (hz.comp (continuous_fst.comp continuous_snd).continuousAt)
  refine ⟨_, ?_, ((t1.add t2).add t3).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)⟩
  · rw [injective_iff_map_eq_zero]
    intro dq hdq
    simp only [add_apply, ContinuousLinearMap.smulRight_apply] at hdq
    have hli := (Fintype.linearIndependent_iff.1 hind)
      ![_, _, _] (by simpa [Fin.sum_univ_three] using hdq)
    have e0 := hli 0
    have e1 := hli 1
    have e2 := hli 2
    simp only [hp, hα₀, mul_zero, Real.exp_zero, hTω, Real.sin_two_pi, zero_mul, neg_zero,
      add_zero, Real.cos_two_pi, one_mul, zero_add, Fin.isValue, cons_val_zero, mul_eq_zero,
      div_eq_zero_iff, OfNat.ofNat_ne_zero, Real.pi_ne_zero, or_self, false_or, cons_val_one,
      cons_val] at e0 e1 e2
    have hk0 : dq.2.1 = 0 := by
      rcases e0 with h | h | h
      · exact absurd h hω₀.ne'
      · exact absurd h hα'0
      · exact h
    rw [hk0, mul_zero, mul_zero, zero_add] at e1
    have hT0 : dq.2.2 = 0 := (mul_eq_zero.1 e1).resolve_left hω₀.ne'
    have hz0 : dq.1 = 0 := by
      rcases e2 with h | h
      · exact h
      · exfalso
        have h' : 2 * Real.pi / ω k₀ * l k₀ = 0 := Real.exp_eq_one_iff _ |>.1 (by linarith)
        rcases mul_eq_zero.1 h' with h'' | h''
        · exact (by positivity : (0 : ℝ) < 2 * Real.pi / ω k₀).ne' h''
        · exact hl₀ h''
    exact Prod.ext hz0 (Prod.ext hk0 hT0)
  · simp only [linSol_sub, Function.comp_apply, smul_eq_mul, Pi.mul_apply, Pi.add_apply]


private lemma continuousOn_solution {G : ℝ → ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ} {L : NNReal}
    (hL : 0 < (L : ℝ)) (hlip : ∀ k r, LipschitzWith L (G k r))
    (hunif : ∀ η > 0, ∃ θ > 0, ∀ k k' r r', |k - k'| < θ → |r - r'| < θ → ∀ y,
      dist (G k r y) (G k' r' y) < η)
    {ψ : ℝ → ℝ → (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ}
    (hψ : ∀ k r w t, HasDerivAt (ψ k r w) (G k r (ψ k r w t)) t)
    (hψ0 : ∀ k r w, ψ k r w 0 = w) {r b : ℝ} {S : Set (ℝ × ℝ × ℝ)}
    (hS : ∀ q ∈ S, q.2.2 ∈ Icc 0 b) {w : ℝ × ℝ × ℝ → Fin 3 → ℝ} (hw : ContinuousOn w S) :
    ContinuousOn (fun q => ψ q.2.1 r (w q) q.2.2) S := by
  rw [Metric.continuousOn_iff]
  intro q hq ε' hε'
  have hb : 0 ≤ b := (hS q hq).1.trans (hS q hq).2
  have hE₁ : 0 < Real.exp (L * b) := Real.exp_pos _
  have hE₂ : 0 ≤ (Real.exp (L * b) - 1) / L := by
    refine div_nonneg ?_ hL.le
    have := Real.add_one_le_exp ((L : ℝ) * b)
    nlinarith [mul_nonneg hL.le hb]
  set E₁ := Real.exp (L * b)
  set E₂ := (Real.exp (L * b) - 1) / L
  obtain ⟨θ, hθ, hθη⟩ := hunif (ε' / (3 * (E₂ + 1))) (by positivity)
  obtain ⟨δw, hδw, hw'⟩ := Metric.continuousOn_iff.1 hw q hq (ε' / (3 * E₁)) (by positivity)
  obtain ⟨δt, hδt, ht'⟩ :=
    Metric.continuousAt_iff.1 (hψ q.2.1 r (w q) q.2.2).continuousAt (ε' / 3) (by positivity)
  refine ⟨min θ (min δw δt), by positivity, fun q' hq' hd => ?_⟩
  have hd1 : dist q'.2.1 q.2.1 ≤ dist q' q := by
    rw [Prod.dist_eq, Prod.dist_eq]; exact le_max_of_le_right (le_max_left _ _)
  have hd2 : dist q'.2.2 q.2.2 ≤ dist q' q := by
    rw [Prod.dist_eq, Prod.dist_eq]; exact le_max_of_le_right (le_max_right _ _)
  have hk : |q'.2.1 - q.2.1| < θ := by
    rw [← Real.dist_eq]; exact hd1.trans_lt (hd.trans_le (min_le_left _ _))
  have hT : dist q'.2.2 q.2.2 < δt :=
    hd2.trans_lt (hd.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hwd : dist (w q') (w q) < ε' / (3 * E₁) :=
    hw' q' hq' (hd.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have h1 := dist_le_of_solutions hL (hlip q.2.1 r) (hψ q'.2.1 r (w q')) (hψ q.2.1 r (w q))
    (η := ε' / (3 * (E₂ + 1)))
    (fun y => (hθη _ _ r r hk (by simpa using hθ) y).le) (hS q' hq')
  rw [hψ0, hψ0] at h1
  have h2 := ht' hT
  have e1 : dist (w q') (w q) * E₁ < ε' / 3 := by
    calc dist (w q') (w q) * E₁ < ε' / (3 * E₁) * E₁ := by gcongr
      _ = ε' / 3 := by field_simp
  have e2 : ε' / (3 * (E₂ + 1)) * E₂ ≤ ε' / 3 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc dist (ψ q'.2.1 r (w q') q'.2.2) (ψ q.2.1 r (w q) q.2.2)
      ≤ dist (ψ q'.2.1 r (w q') q'.2.2) (ψ q.2.1 r (w q) q'.2.2) +
        dist (ψ q.2.1 r (w q) q'.2.2) (ψ q.2.1 r (w q) q.2.2) := dist_triangle _ _ _
    _ < ε' / 3 + ε' / 3 + ε' / 3 := by linarith
    _ = ε' := by ring



private lemma exists_field_package {F : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ}
    {J : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {U : Set (ℝ × (Fin 3 → ℝ))}
    (hU : IsOpen U)
    (hJ : ∀ q ∈ U, HasFDerivAt (F q.1)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (J q.1 q.2))) q.2)
    (hJc : ContinuousOn (fun q : ℝ × (Fin 3 → ℝ) => J q.1 q.2) U)
    {a b : ℝ} (hab : a ≤ b) {e : ℝ → Fin 3 → ℝ} (he : ContinuousOn e (Icc a b))
    (heU : ∀ k ∈ Icc a b, (k, e k) ∈ U) (hF0 : ∀ k ∈ Icc a b, F k (e k) = 0)
    {R : ℝ} (hR : 0 < R) :
    ∃ r₀ > 0, ∃ L : NNReal, 0 < (L : ℝ) ∧ ∃ G : ℝ → ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ,
      Continuous (fun p : ℝ × ℝ × (Fin 3 → ℝ) => G p.1 p.2.1 p.2.2) ∧
      (∀ k r, LipschitzWith L (G k r)) ∧
      (∀ k ∈ Icc a b, ∀ y, ‖y‖ ≤ R → G k 0 y = J k (e k) *ᵥ y) ∧
      (∀ k ∈ Icc a b, ∀ r ∈ Icc 0 r₀, ∀ y, ‖y‖ ≤ R → r • G k r y = F k (e k + r • y)) ∧
      (∀ η > 0, ∃ θ > 0, ∀ k k' r r', |k - k'| < θ → |r - r'| < θ → ∀ y,
        dist (G k r y) (G k' r' y) < η) := by
  obtain ⟨r₀, B, T⟩ := exists_tubeData hU hJ hJc hab he heU hF0 hR
  have hB0 := T.B_nonneg
  refine ⟨r₀, T.hr₀, ⟨3 * B + 1, by positivity⟩, by
    change (0 : ℝ) < 3 * B + 1; linarith, blowup J e a b r₀ R, T.continuous, T.lipschitz,
    fun k hk y hy => T.blowup_zero hk hy, fun k hk r hr y hy => T.smul_blowup hk hr hy,
    T.uniform⟩

private theorem exists_periodic_of_adapted {F : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ}
    {J : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {U : Set (ℝ × (Fin 3 → ℝ))}
    (hU : IsOpen U)
    (hJ : ∀ q ∈ U, HasFDerivAt (F q.1)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (J q.1 q.2))) q.2)
    (hJc : ContinuousOn (fun q : ℝ × (Fin 3 → ℝ) => J q.1 q.2) U)
    {k₀ δ : ℝ} (hδ : 0 < δ) {e : ℝ → Fin 3 → ℝ}
    (he : ContinuousOn e (Icc (k₀ - δ) (k₀ + δ)))
    (heU : ∀ k ∈ Icc (k₀ - δ) (k₀ + δ), (k, e k) ∈ U)
    (hF0 : ∀ k ∈ Icc (k₀ - δ) (k₀ + δ), F k (e k) = 0)
    {α ω l : ℝ → ℝ} {u v z : ℝ → Fin 3 → ℝ}
    (hαc : ContinuousOn α (Icc (k₀ - δ) (k₀ + δ))) (hlc : ContinuousOn l (Icc (k₀ - δ) (k₀ + δ)))
    (huc : ContinuousOn u (Icc (k₀ - δ) (k₀ + δ))) (hvc : ContinuousOn v (Icc (k₀ - δ) (k₀ + δ)))
    (hzc : ContinuousOn z (Icc (k₀ - δ) (k₀ + δ)))
    (hAu : ∀ k ∈ Icc (k₀ - δ) (k₀ + δ), J k (e k) *ᵥ u k = α k • u k + ω k • v k)
    (hAv : ∀ k ∈ Icc (k₀ - δ) (k₀ + δ), J k (e k) *ᵥ v k = α k • v k - ω k • u k)
    (hAz : ∀ k ∈ Icc (k₀ - δ) (k₀ + δ), J k (e k) *ᵥ z k = l k • z k)
    (hα₀ : α k₀ = 0) (hω₀ : 0 < ω k₀) (hl₀ : l k₀ ≠ 0)
    {α' ω' : ℝ} (hα' : HasDerivAt α α' k₀) (hα'0 : α' ≠ 0) (hω' : HasDerivAt ω ω' k₀)
    (hind : LinearIndependent ℝ ![u k₀, v k₀, z k₀]) :
    ∀ ε > 0, ∃ k T : ℝ, ∃ γ : ℝ → Fin 3 → ℝ, |k - k₀| < ε ∧ 0 < T ∧
      |T - 2 * Real.pi / ω k₀| < ε ∧ (∀ t, HasDerivAt γ (F k (γ t)) t) ∧
      (∀ t, γ (t + T) = γ t) ∧ (∃ t, γ t ≠ γ 0) ∧ ∀ t, dist (γ t) (e k₀) < ε := by
  intro ε hε
  have hK : Icc (k₀ - δ) (k₀ + δ) ∈ 𝓝 k₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hk₀K : k₀ ∈ Icc (k₀ - δ) (k₀ + δ) := ⟨by linarith, by linarith⟩
  set T₀ : ℝ := 2 * Real.pi / ω k₀ with hT₀
  have hT₀pos : 0 < T₀ := by positivity
  set bb : ℝ := 2 * T₀ with hbb
  have hbb0 : 0 ≤ bb := by positivity
  -- bounds on the compact parameter interval
  obtain ⟨Ma, hMa⟩ := isCompact_Icc.exists_bound_of_continuousOn hαc
  obtain ⟨Ml, hMl⟩ := isCompact_Icc.exists_bound_of_continuousOn hlc
  obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn huc
  obtain ⟨Mv, hMv⟩ := isCompact_Icc.exists_bound_of_continuousOn hvc
  obtain ⟨Mz, hMz⟩ := isCompact_Icc.exists_bound_of_continuousOn hzc
  have hMa0 : 0 ≤ Ma := (norm_nonneg _).trans (hMa k₀ hk₀K)
  have hMl0 : 0 ≤ Ml := (norm_nonneg _).trans (hMl k₀ hk₀K)
  have hMu0 : 0 ≤ Mu := (norm_nonneg _).trans (hMu k₀ hk₀K)
  have hMv0 : 0 ≤ Mv := (norm_nonneg _).trans (hMv k₀ hk₀K)
  have hMz0 : 0 ≤ Mz := (norm_nonneg _).trans (hMz k₀ hk₀K)
  set M : ℝ := Real.exp (bb * Ma) * (Mu + Mv) + Real.exp (bb * Ml) * Mz with hM
  have hMuM : Mu ≤ M := by
    have h1 : 1 ≤ Real.exp (bb * Ma) := Real.one_le_exp (by positivity)
    nlinarith [Real.exp_pos (bb * Ml)]
  have hM0 : 0 ≤ M := hMu0.trans hMuM
  set R : ℝ := M + 1 with hRdef
  have hR : 0 < R := by linarith
  have hχb : ∀ k ∈ Icc (k₀ - δ) (k₀ + δ), ∀ ζ, |ζ| ≤ 1 → ∀ t ∈ Icc 0 bb,
      ‖linSol α ω l u v z k ζ t‖ ≤ M := fun k hk ζ hζ t ht =>
    norm_linSol_le (by simpa using hMa k hk) (by simpa using hMl k hk) (hMu k hk) (hMv k hk)
      (hMz k hk) hζ ht
  -- the blown-up field
  obtain ⟨r₀, hr₀, L, hLpos, G, hGc, hlip, hGzero, hGsmul, hGunif⟩ :=
    exists_field_package hU hJ hJc (by linarith : k₀ - δ ≤ k₀ + δ) he heU hF0 hR
  -- global solutions
  have hex : ∀ k r w, ∃ x : ℝ → Fin 3 → ℝ, x 0 = w ∧ ∀ t, HasDerivAt x (G k r (x t)) t := by
    intro k r w
    have h1 : Continuous fun p : ℝ × (Fin 3 → ℝ) => ((k, r, p.2) : ℝ × ℝ × (Fin 3 → ℝ)) := by
      fun_prop
    have hc : Continuous (Function.uncurry fun (_ : ℝ) (y : Fin 3 → ℝ) => G k r y) :=
      hGc.comp h1
    obtain ⟨x, hx, -⟩ :=
      MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
        (fun _ y => G k r y) 0 w L hc (fun _ => hlip k r)
    exact ⟨x, hx.1, hx.2⟩
  choose ψ hψ0 hψ using hex
  have huniq : ∀ k r (x₁ x₂ : ℝ → Fin 3 → ℝ), (∀ t, HasDerivAt x₁ (G k r (x₁ t)) t) →
      (∀ t, HasDerivAt x₂ (G k r (x₂ t)) t) → x₁ 0 = x₂ 0 → x₁ = x₂ := by
    intro k r x₁ x₂ h₁ h₂ h0
    exact ODE_solution_unique_univ (v := fun _ => G k r) (s := fun _ => univ) (K := L)
      (fun _ => (hlip k r).lipschitzOnWith) (fun t => ⟨h₁ t, trivial⟩)
      (fun t => ⟨h₂ t, trivial⟩) h0
  -- at `r = 0` the solutions are the linear ones
  have hψχ : ∀ k ∈ Icc (k₀ - δ) (k₀ + δ), ∀ ζ, |ζ| ≤ 1 → ∀ t ∈ Icc 0 bb,
      ψ k 0 (u k + ζ • z k) t = linSol α ω l u v z k ζ t := by
    intro k hk ζ hζ t ht
    have hlin := hasDerivAt_linSol (ζ := ζ) (hAu k hk) (hAv k hk) (hAz k hk)
    have hd := dist_le_of_approx_trajectories_ODE (v := fun _ => G k 0) (K := L)
      (fun _ => hlip k 0) (f := ψ k 0 (u k + ζ • z k))
      (f' := fun t => G k 0 (ψ k 0 (u k + ζ • z k) t)) (εf := 0)
      (g := linSol α ω l u v z k ζ) (g' := fun t => J k (e k) *ᵥ linSol α ω l u v z k ζ t)
      (εg := 0) (δ := 0) (a := 0) (b := bb)
      (fun t _ => (hψ _ _ _ t).continuousAt.continuousWithinAt)
      (fun t _ => (hψ _ _ _ t).hasDerivWithinAt) (fun t _ => by simp)
      (fun t _ => (hlin t).continuousAt.continuousWithinAt)
      (fun t _ => (hlin t).hasDerivWithinAt)
      (fun t ht' => by
        rw [hGzero k hk _ ((hχb k hk ζ hζ t (Ico_subset_Icc_self ht')).trans
          (by linarith))]
        simp)
      (by rw [hψ0, linSol_zero, dist_self]) t ht
    rw [add_zero, gronwallBound_ε0_δ0] at hd
    exact dist_le_zero.1 hd
  -- the return map at `r = 0` and its derivative
  obtain ⟨Lr, hLr_inj, hLr⟩ := hasFDerivAt_ret hα' hω' (hlc.continuousAt hK)
    (huc.continuousAt hK) (hvc.continuousAt hK) (hzc.continuousAt hK) hα₀ hω₀ hl₀ hα'0 hind
  have hTω : T₀ * ω k₀ = 2 * Real.pi := by rw [hT₀]; field_simp
  have hg0 : linSol α ω l u v z k₀ 0 T₀ - (u k₀ + (0 : ℝ) • z k₀) = 0 := by
    rw [linSol_sub]; simp [hα₀, hTω]
  obtain ⟨ρ₁, hρ₁, c, hc, hzero⟩ := exists_zero_of_hasFDerivAt hLr hg0 hLr_inj (by simp)
  -- continuity data at the Hopf point
  obtain ⟨δe, hδe, hδe'⟩ := Metric.continuousAt_iff.1 (he.continuousAt hK) (ε / 2) (by positivity)
  have hv0 : v k₀ ≠ 0 := hind.ne_zero 1
  have hG0 : G k₀ 0 (u k₀) = ω k₀ • v k₀ := by
    rw [hGzero k₀ hk₀K _ ((hMu k₀ hk₀K).trans (hMuM.trans (by linarith))), hAu k₀ hk₀K, hα₀,
      zero_smul, zero_add]
  have hG0pos : 0 < ‖G k₀ 0 (u k₀)‖ := by rw [hG0]; exact norm_pos_iff.2 (smul_ne_zero hω₀.ne' hv0)
  obtain ⟨θ₃, hθ₃, hθ₃'⟩ := Metric.continuousAt_iff.1
    (hGc.continuousAt (x := ((k₀, 0, u k₀) : ℝ × ℝ × (Fin 3 → ℝ)))) _ hG0pos
  have hwc : ContinuousAt (fun q : ℝ × ℝ × ℝ => u q.2.1 + q.1 • z q.2.1) (0, k₀, T₀) := by
    have h1 : ContinuousAt (fun q : ℝ × ℝ × ℝ => u q.2.1) (0, k₀, T₀) :=
      (huc.continuousAt hK).comp (continuous_fst.comp continuous_snd).continuousAt
    have h2 : ContinuousAt (fun q : ℝ × ℝ × ℝ => z q.2.1) (0, k₀, T₀) :=
      (hzc.continuousAt hK).comp (continuous_fst.comp continuous_snd).continuousAt
    exact h1.add (continuous_fst.continuousAt.smul h2)
  obtain ⟨δw, hδw, hδw'⟩ := Metric.continuousAt_iff.1 hwc θ₃ hθ₃
  -- the radius
  set ρ : ℝ := min (min ρ₁ (min (δ / 2) 1)) (min (min (T₀ / 2) (ε / 2))
    (min (δe / 2) (min (δw / 2) (θ₃ / 2)))) with hρ
  have hρpos : 0 < ρ := by positivity
  have hρρ₁ : ρ ≤ ρ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hρδ : ρ ≤ δ / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ1 : ρ ≤ 1 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρT : ρ ≤ T₀ / 2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρε : ρ ≤ ε / 2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρe : ρ ≤ δe / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρw : ρ ≤ δw / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hρθ : ρ ≤ θ₃ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hcoord : ∀ q ∈ closedBall ((0, k₀, T₀) : ℝ × ℝ × ℝ) ρ,
      |q.1| ≤ ρ ∧ |q.2.1 - k₀| ≤ ρ ∧ |q.2.2 - T₀| ≤ ρ := by
    intro q hq
    rw [mem_closedBall, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq,
      sub_zero] at hq
    exact ⟨(le_max_left _ _).trans hq, ((le_max_left _ _).trans (le_max_right _ _)).trans hq,
      ((le_max_right _ _).trans (le_max_right _ _)).trans hq⟩
  have hqK : ∀ q ∈ closedBall ((0, k₀, T₀) : ℝ × ℝ × ℝ) ρ, q.2.1 ∈ Icc (k₀ - δ) (k₀ + δ) := by
    intro q hq
    have := (abs_le.1 ((hcoord q hq).2.1)); constructor <;> linarith
  have hqT : ∀ q ∈ closedBall ((0, k₀, T₀) : ℝ × ℝ × ℝ) ρ, q.2.2 ∈ Icc 0 bb := by
    intro q hq
    have := (abs_le.1 ((hcoord q hq).2.2)); constructor <;> linarith
  have hqζ : ∀ q ∈ closedBall ((0, k₀, T₀) : ℝ × ℝ × ℝ) ρ, |q.1| ≤ 1 :=
    fun q hq => (hcoord q hq).1.trans hρ1
  -- the amplitude
  set E₂ : ℝ := (Real.exp (L * bb) - 1) / L with hE₂
  have hE₂0 : 0 ≤ E₂ := by
    refine div_nonneg ?_ hLpos.le
    have := Real.add_one_le_exp ((L : ℝ) * bb)
    nlinarith [mul_nonneg hLpos.le hbb0]
  set η₀ : ℝ := min (c * ρ) (1 / 2) / (E₂ + 1) with hη₀
  have hη₀pos : 0 < η₀ := by positivity
  have hη₀E : η₀ * E₂ ≤ min (c * ρ) (1 / 2) := by
    rw [hη₀, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [min_le_left (c * ρ) (1 / 2), (by positivity : 0 < min (c * ρ) (1 / 2))]
  obtain ⟨θ, hθ, hθη⟩ := hGunif η₀ hη₀pos
  set r : ℝ := min r₀ (min (θ / 2) (min (θ₃ / 2) (ε / (4 * R)))) with hr
  have hrpos : 0 < r := by positivity
  have hrr₀ : r ∈ Icc 0 r₀ := ⟨hrpos.le, min_le_left _ _⟩
  have hrθ : r < θ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hrθ₃ : r < θ₃ := ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _))).trans_lt (by linarith)
  have hrR : r * R ≤ ε / 4 := by
    have : r ≤ ε / (4 * R) := (min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _))
    calc r * R ≤ ε / (4 * R) * R := by gcongr
      _ = ε / 4 := by field_simp
  -- the closeness of the solutions with `r > 0` to the linear ones
  have hclose : ∀ k ∈ Icc (k₀ - δ) (k₀ + δ), ∀ w : Fin 3 → ℝ, ∀ t ∈ Icc 0 bb,
      dist (ψ k r w t) (ψ k 0 w t) ≤ η₀ * E₂ := by
    intro k hk w t ht
    have := dist_le_of_solutions hLpos (hlip k 0) (hψ k r w) (hψ k 0 w) (η := η₀)
      (fun y => (hθη k k r 0 (by simpa using hθ) (by rw [sub_zero, abs_of_pos hrpos]; exact hrθ)
        y).le) ht
    rwa [hψ0, hψ0, dist_self, zero_mul, zero_add] at this
  -- the zero of the return map
  set D : ℝ × ℝ × ℝ → Fin 3 → ℝ := fun q =>
    ψ q.2.1 r (u q.2.1 + q.1 • z q.2.1) q.2.2 - (u q.2.1 + q.1 • z q.2.1) with hD
  have hwcont : ContinuousOn (fun q : ℝ × ℝ × ℝ => u q.2.1 + q.1 • z q.2.1)
      (closedBall ((0, k₀, T₀) : ℝ × ℝ × ℝ) ρ) := by
    have h1 := huc.comp (continuous_fst.comp continuous_snd).continuousOn (fun q hq => hqK q hq)
    have h2 := hzc.comp (continuous_fst.comp continuous_snd).continuousOn (fun q hq => hqK q hq)
    exact h1.add (continuous_fst.continuousOn.smul h2)
  have hDc : ContinuousOn D (closedBall ((0, k₀, T₀) : ℝ × ℝ × ℝ) ρ) :=
    (continuousOn_solution hLpos hlip hGunif hψ hψ0 (r := r) hqT hwcont).sub hwcont
  have hDg : ∀ q ∈ closedBall ((0, k₀, T₀) : ℝ × ℝ × ℝ) ρ,
      ‖D q - (linSol α ω l u v z q.2.1 q.1 q.2.2 - (u q.2.1 + q.1 • z q.2.1))‖ ≤ c * ρ := by
    intro q hq
    have h1 := hψχ q.2.1 (hqK q hq) q.1 (hqζ q hq) q.2.2 (hqT q hq)
    have h2 := hclose q.2.1 (hqK q hq) (u q.2.1 + q.1 • z q.2.1) q.2.2 (hqT q hq)
    rw [h1] at h2
    simp only [hD, sub_sub_sub_cancel_right]
    rw [← dist_eq_norm]
    exact h2.trans (hη₀E.trans (min_le_left _ _))
  obtain ⟨q, hq, hDq⟩ := hzero ρ hρpos hρρ₁ D hDc hDg
  -- the periodic orbit
  obtain ⟨hqζ', hqk', hqT'⟩ := hcoord q hq
  have hk := hqK q hq
  set k := q.2.1 with hkdef
  set Tq := q.2.2 with hTqdef
  set w := u k + q.1 • z k with hw
  set x := ψ k r w with hx
  have hxT : x Tq = x 0 := by
    have : ψ k r w Tq - w = 0 := hDq
    rw [sub_eq_zero] at this
    rw [hx, this, hψ0]
  have hTpos : 0 < Tq := by have := abs_le.1 hqT'; linarith
  have hper : ∀ t, x (t + Tq) = x t := by
    have := huniq k r (fun t => x (t + Tq)) x
      (fun t => (hψ k r w (t + Tq)).comp_add_const t Tq) (hψ k r w) (by simpa using hxT)
    exact fun t => congrFun this t
  have hxb : ∀ t, ‖x t‖ ≤ M + 1 / 2 := by
    have hb' : ∀ t ∈ Icc 0 Tq, ‖x t‖ ≤ M + 1 / 2 := by
      intro t ht
      have htb : t ∈ Icc 0 bb := ⟨ht.1, ht.2.trans (hqT q hq).2⟩
      have h1 := hclose k hk w t htb
      rw [hψχ k hk q.1 (hqζ q hq) t htb] at h1
      have h2 := hχb k hk q.1 (hqζ q hq) t htb
      calc ‖x t‖ ≤ dist (x t) (linSol α ω l u v z k q.1 t) + ‖linSol α ω l u v z k q.1 t‖ := by
            rw [dist_eq_norm]; exact norm_le_norm_sub_add _ _
        _ ≤ 1 / 2 + M := add_le_add (h1.trans (hη₀E.trans (min_le_right _ _))) h2
        _ = M + 1 / 2 := by ring
    intro t
    obtain ⟨t', ht', heq⟩ := Function.Periodic.exists_mem_Ico₀ (c := Tq) (fun t => hper t)
      hTpos t
    rw [heq]
    exact hb' t' (Ico_subset_Icc_self ht')
  have hxR : ∀ t, ‖x t‖ ≤ R := fun t => (hxb t).trans (by linarith)
  have hγ : ∀ t, HasDerivAt (fun t => e k + r • x t) (F k (e k + r • x t)) t := by
    intro t
    have := ((hψ k r w t).const_smul r).const_add (e k)
    rwa [hGsmul k hk r hrr₀ _ (hxR t)] at this
  refine ⟨k, Tq, fun t => e k + r • x t, ?_, hTpos, ?_, hγ, ?_, ?_, ?_⟩
  · exact hqk'.trans_lt (by linarith)
  · exact hqT'.trans_lt (by linarith)
  · intro t; simp only [hper]
  · by_contra hcon
    simp only [ne_eq, not_exists, not_not] at hcon
    have hconst : (fun t => e k + r • x t) = fun _ => e k + r • x 0 := funext hcon
    have h0 := hγ 0
    rw [hconst] at h0
    have hF := (hasDerivAt_const (0 : ℝ) (e k + r • x 0)).unique h0
    rw [← hGsmul k hk r hrr₀ _ (hxR 0)] at hF
    have hGz : G k r w = 0 := by
      rcases smul_eq_zero.1 hF.symm with h | h
      · exact absurd h hrpos.ne'
      · rwa [hx, hψ0] at h
    have hdist : dist ((k, r, w) : ℝ × ℝ × (Fin 3 → ℝ)) (k₀, 0, u k₀) < θ₃ := by
      have hw' : dist w (u k₀) < θ₃ := by
        have := hδw' (x := q) ((mem_closedBall.1 hq).trans_lt (by linarith))
        simpa [hw] using this
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hrpos]
      exact max_lt (hqk'.trans_lt (by linarith)) (max_lt hrθ₃ hw')
    have := hθ₃' hdist
    rw [hGz, dist_comm, dist_zero_right] at this
    exact lt_irrefl _ this
  · intro t
    have h1 : dist (e k) (e k₀) < ε / 2 := hδe' (by
      rw [Real.dist_eq]; exact hqk'.trans_lt (by linarith))
    calc dist (e k + r • x t) (e k₀) ≤ dist (e k) (e k₀) + ‖r • x t‖ := by
          rw [dist_eq_norm, dist_eq_norm, add_sub_right_comm]; exact norm_add_le _ _
      _ < ε / 2 + r * R := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrpos]
          exact add_lt_add_of_lt_of_le h1 (mul_le_mul_of_nonneg_left (hxR t) hrpos.le)
      _ ≤ ε := by linarith

section Spectral
open Polynomial


private lemma charpoly_eq_factor (A : Matrix (Fin 3) (Fin 3) ℝ) {l a s : ℝ}
    (h2 : A.charpoly.coeff 2 = -l - 2 * a) (h1 : A.charpoly.coeff 1 = s + 2 * a * l)
    (h0 : A.charpoly.coeff 0 = -l * s) :
    A.charpoly = (X - C l) * (X ^ 2 - C (2 * a) * X + C s) := by
  obtain ⟨c2, c1, c0⟩ := charpoly_coeff_fin_three A
  rw [charpoly_fin_three]
  have e2 : A.trace = l + 2 * a := by linarith
  have e1 : A 0 0 * A 1 1 - A 0 1 * A 1 0 + (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
      (A 1 1 * A 2 2 - A 1 2 * A 2 1) = s + 2 * a * l := by rw [← c1, h1]
  have e0 : A.det = l * s := by linarith
  rw [e2, e1, e0]
  simp only [map_add, map_mul]
  ring

private lemma factor_mul_eq_zero (A : Matrix (Fin 3) (Fin 3) ℝ) {l a s : ℝ}
    (h2 : A.charpoly.coeff 2 = -l - 2 * a) (h1 : A.charpoly.coeff 1 = s + 2 * a * l)
    (h0 : A.charpoly.coeff 0 = -l * s) :
    (A - l • 1) * (A * A - (2 * a) • A + s • 1) = 0 ∧
      (A * A - (2 * a) • A + s • 1) * (A - l • 1) = 0 := by
  have hp := charpoly_eq_factor A h2 h1 h0
  have h := aeval_self_charpoly A
  have e1 : aeval A (X - C l) = A - l • 1 := by
    simp [Algebra.algebraMap_eq_smul_one]
  have e2 : aeval A (X ^ 2 - C (2 * a) * X + C s) = A * A - (2 * a) • A + s • 1 := by
    simp [Algebra.algebraMap_eq_smul_one, pow_two]
    module
  constructor
  · rw [← e1, ← e2, ← map_mul, ← hp, h]
  · rw [← e1, ← e2, ← map_mul, mul_comm, ← hp, h]

-- From the factorization `(X - l)(X² - 2aX + s)` of the characteristic polynomial and
-- `ω² = s - a²`, the vectors `u`, `v`, `z` satisfy `A u = a u + ω v`, `A v = a v - ω u` and
-- `A z = l z`.
private lemma mulVec_relations (A : Matrix (Fin 3) (Fin 3) ℝ) {l a s ω : ℝ}
    (h2 : A.charpoly.coeff 2 = -l - 2 * a) (h1 : A.charpoly.coeff 1 = s + 2 * a * l)
    (h0 : A.charpoly.coeff 0 = -l * s) (hω : ω ^ 2 = s - a ^ 2) (hω0 : ω ≠ 0)
    (u₀ z₀ : Fin 3 → ℝ) :
    let u := (A - l • 1) *ᵥ u₀
    let v := ω⁻¹ • (A *ᵥ u - a • u)
    let z := (A * A - (2 * a) • A + s • 1) *ᵥ z₀
    A *ᵥ u = a • u + ω • v ∧ A *ᵥ v = a • v - ω • u ∧ A *ᵥ z = l • z := by
  intro u v z
  obtain ⟨hP, hQ⟩ := factor_mul_eq_zero A h2 h1 h0
  have hz : (A - l • 1) *ᵥ z = 0 := by
    simp only [z, mulVec_mulVec, hP, zero_mulVec]
  have hu : (A * A - (2 * a) • A + s • 1) *ᵥ u = 0 := by
    simp only [u, mulVec_mulVec, hQ, zero_mulVec]
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hz
  rw [add_mulVec, sub_mulVec, ← mulVec_mulVec, smul_mulVec, smul_mulVec, one_mulVec] at hu
  refine ⟨?_, ?_, hz⟩
  · simp only [v, smul_smul, mul_inv_cancel₀ hω0, one_smul]; abel
  · simp only [v, mulVec_smul, mulVec_sub]
    have hAu : A *ᵥ (A *ᵥ u) = (2 * a) • A *ᵥ u - s • u := by
      rw [← sub_eq_zero, ← hu]; abel
    rw [hAu]
    have hs : s = a ^ 2 + ω ^ 2 := by linarith
    ext i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [hs]
    field_simp
    ring



private lemma exists_mulVec_ne_zero {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M ≠ 0) :
    ∃ x : Fin 3 → ℝ, M *ᵥ x ≠ 0 := by
  by_contra h
  simp only [ne_eq, not_exists, not_not] at h
  apply hM
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [mulVec_single_one] using this

private lemma sub_smul_one_ne_zero {A : Matrix (Fin 3) (Fin 3) ℝ} {l : ℝ} (htr : A.trace = l)
    (hl : l ≠ 0) : A - l • 1 ≠ 0 := by
  intro h
  rw [sub_eq_zero] at h
  rw [h, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at htr
  apply hl; push_cast at htr; linarith

private lemma sq_add_smul_one_ne_zero (A : Matrix (Fin 3) (Fin 3) ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    A * A - (2 * 0 : ℝ) • A + (ω ^ 2) • 1 ≠ 0 := by
  intro h
  have h' : A * A = (-ω ^ 2) • 1 := by
    rw [← sub_eq_zero, ← h]; simp [neg_smul]
  have hd := congrArg det h'
  rw [det_mul, det_smul, det_one, Fintype.card_fin] at hd
  have : 0 < ω ^ 2 := by positivity
  have e : (-ω ^ 2) ^ 3 * (1 : ℝ) = -(ω ^ 2) ^ 3 := by ring
  nlinarith [mul_self_nonneg A.det, pow_pos this 3]

private lemma linearIndependent_of_rot {A : Matrix (Fin 3) (Fin 3) ℝ} {u v z : Fin 3 → ℝ} {ω l : ℝ}
    (hω : ω ≠ 0) (hu0 : u ≠ 0) (hz0 : z ≠ 0) (hu : A *ᵥ u = ω • v) (hv : A *ᵥ v = -(ω • u))
    (hz : A *ᵥ z = l • z) : LinearIndependent ℝ ![u, v, z] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hg
  suffices H : ∀ x y w : ℝ, x • u + y • v + w • z = 0 → x = 0 ∧ y = 0 ∧ w = 0 by
    obtain ⟨h0, h1, h2⟩ := H _ _ _ hg
    intro i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  intro x y w hg
  have h1 : A *ᵥ (x • u + y • v + w • z) = 0 := by rw [hg, mulVec_zero]
  rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul, hu, hv, hz] at h1
  have h2 : A *ᵥ (x • ω • v + y • -(ω • u) + w • l • z) = 0 := by rw [h1, mulVec_zero]
  rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul, mulVec_smul,
    mulVec_neg, mulVec_smul, mulVec_smul, hu, hv, hz] at h2
  have hw : w = 0 := by
    have : (w * (ω ^ 2 + l ^ 2)) • z = 0 := by
      have e : (w * (ω ^ 2 + l ^ 2)) • z = ω ^ 2 • (x • u + y • v + w • z) +
          (x • ω • -(ω • u) + y • -(ω • ω • v) + w • l • l • z) := by module
      rw [e, hg, h2, smul_zero, zero_add]
    rcases smul_eq_zero.1 this with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact h
      · exfalso
        have : 0 < ω ^ 2 := by positivity
        nlinarith [sq_nonneg l]
    · exact absurd h hz0
  subst hw
  have hxy : (ω * (x ^ 2 + y ^ 2)) • u = 0 := by
    have e : (ω * (x ^ 2 + y ^ 2)) • u = (ω * x) • (x • u + y • v + (0 : ℝ) • z) -
        y • (x • ω • v + y • -(ω • u) + (0 : ℝ) • l • z) := by module
    rw [e, hg, h1, smul_zero, smul_zero, sub_zero]
  rcases smul_eq_zero.1 hxy with h | h
  · have h' : x ^ 2 + y ^ 2 = 0 := (mul_eq_zero.1 h).resolve_left hω
    have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    exact ⟨hx, hy, rfl⟩
  · exact absurd h hu0



private lemma exists_root_curve {c₂ c₁ c₀ : ℝ → ℝ} {k₀ : ℝ}
    (hc₂ : ContDiffAt ℝ 1 c₂ k₀) (hc₁ : ContDiffAt ℝ 1 c₁ k₀) (hc₀ : ContDiffAt ℝ 1 c₀ k₀)
    (h1 : 0 < c₁ k₀) (h : c₂ k₀ * c₁ k₀ = c₀ k₀) :
    ∃ l : ℝ → ℝ, ContDiffAt ℝ 1 l k₀ ∧ l k₀ = -c₂ k₀ ∧
      ∀ᶠ k in 𝓝 k₀, l k ^ 3 + c₂ k * l k ^ 2 + c₁ k * l k + c₀ k = 0 := by
  set f : ℝ × ℝ → ℝ := fun q => q.2 ^ 3 + c₂ q.1 * q.2 ^ 2 + c₁ q.1 * q.2 + c₀ q.1 with hf
  set u : ℝ × ℝ := (k₀, -c₂ k₀) with hu
  have cdf : ContDiffAt ℝ 1 f u := by
    have e2 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => c₂ q.1) u := hc₂.comp u contDiffAt_fst
    have e1 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => c₁ q.1) u := hc₁.comp u contDiffAt_fst
    have e0 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => c₀ q.1) u := hc₀.comp u contDiffAt_fst
    exact (((contDiffAt_snd.pow 3).add (e2.mul (contDiffAt_snd.pow 2))).add
      (e1.mul contDiffAt_snd)).add e0
  have hfu : f u = 0 := by simp only [hf, hu]; linear_combination -h
  set p' : ℝ := c₂ k₀ ^ 2 + c₁ k₀ with hp'
  have hp'pos : 0 < p' := by positivity
  set D := fderiv ℝ f u ∘L ContinuousLinearMap.inr ℝ ℝ ℝ with hD
  have hD1 : D 1 = p' := by
    have h₁ : HasDerivAt (fun y => f (k₀, y)) (D 1) (-c₂ k₀) :=
      (((cdf.differentiableAt one_ne_zero).hasFDerivAt).comp (-c₂ k₀)
        (hasFDerivAt_prodMk_right k₀ (-c₂ k₀))).hasDerivAt
    have h₂ : HasDerivAt (fun y => f (k₀, y))
        (3 * (-c₂ k₀) ^ 2 + c₂ k₀ * (2 * (-c₂ k₀)) + c₁ k₀) (-c₂ k₀) := by
      have := (((hasDerivAt_pow 3 (-c₂ k₀)).add ((hasDerivAt_pow 2 (-c₂ k₀)).const_mul (c₂ k₀))).add
        ((hasDerivAt_id (-c₂ k₀)).const_mul (c₁ k₀))).add_const (c₀ k₀)
      convert this using 1
      · simp [hf]
      · simp
    rw [h₁.unique h₂, hp']; ring
  have if₂ : D.IsInvertible := by
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := p'⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      ?_ ?_
    · ext; simp [hD1, hp'pos.ne']
    · ext; simp [hD1, hp'pos.ne']
  refine ⟨cdf.implicitFunction one_ne_zero if₂, cdf.contDiffAt_implicitFunction one_ne_zero if₂,
    cdf.implicitFunction_apply_self one_ne_zero if₂, ?_⟩
  filter_upwards [cdf.eventually_apply_implicitFunction one_ne_zero if₂] with k hk
  rw [hfu] at hk
  exact hk

private lemma root_deriv_relation {c₂ c₁ c₀ l : ℝ → ℝ} {k₀ d₂ d₁ d₀ dl : ℝ}
    (hc₂ : HasDerivAt c₂ d₂ k₀) (hc₁ : HasDerivAt c₁ d₁ k₀) (hc₀ : HasDerivAt c₀ d₀ k₀)
    (hl : HasDerivAt l dl k₀)
    (hroot : ∀ᶠ k in 𝓝 k₀, l k ^ 3 + c₂ k * l k ^ 2 + c₁ k * l k + c₀ k = 0) :
    (3 * l k₀ ^ 2 + 2 * c₂ k₀ * l k₀ + c₁ k₀) * dl + d₂ * l k₀ ^ 2 + d₁ * l k₀ + d₀ = 0 := by
  have h : HasDerivAt (fun k => l k ^ 3 + c₂ k * l k ^ 2 + c₁ k * l k + c₀ k)
      ((3 * l k₀ ^ 2 + 2 * c₂ k₀ * l k₀ + c₁ k₀) * dl + d₂ * l k₀ ^ 2 + d₁ * l k₀ + d₀) k₀ := by
    have := (((hl.pow 3).add (hc₂.mul (hl.pow 2))).add (hc₁.mul hl)).add hc₀
    convert this using 1
    simp; ring
  have h0 : HasDerivAt (fun k => l k ^ 3 + c₂ k * l k ^ 2 + c₁ k * l k + c₀ k) 0 k₀ :=
    (hasDerivAt_const k₀ (0 : ℝ)).congr_of_eventuallyEq hroot
  exact h.unique h0

private lemma eventually_contDiffAt_branch {F : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ}
    {J : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {U : Set (ℝ × (Fin 3 → ℝ))}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 3 → ℝ) => F q.1 q.2) U)
    (hJ : ∀ q ∈ U, HasFDerivAt (F q.1)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (J q.1 q.2))) q.2)
    {k₀ : ℝ} {e : ℝ → Fin 3 → ℝ} (hU₀ : (k₀, e k₀) ∈ U) (he : ∀ᶠ k in 𝓝 k₀, F k (e k) = 0)
    (hec : ContinuousAt e k₀) (hdet : (J k₀ (e k₀)).det ≠ 0) :
    ∀ᶠ k in 𝓝 k₀, ContDiffAt ℝ 1 e k := by
  set f : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ := fun q => F q.1 q.2 with hf
  set u : ℝ × (Fin 3 → ℝ) := (k₀, e k₀) with hu
  have cdf : ContDiffAt ℝ 1 f u := hF.contDiffAt (hU.mem_nhds hU₀)
  have hD : fderiv ℝ f u ∘L ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ) =
      LinearMap.toContinuousLinearMap (Matrix.toLin' (J k₀ (e k₀))) := by
    have h₁ : HasFDerivAt (fun x => f (k₀, x))
        (fderiv ℝ f u ∘L ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ)) (e k₀) :=
      ((cdf.differentiableAt one_ne_zero).hasFDerivAt).comp (e k₀)
        (hasFDerivAt_prodMk_right k₀ (e k₀))
    exact h₁.unique (hJ u hU₀)
  have hunit : IsUnit (J k₀ (e k₀)).det := isUnit_iff_ne_zero.2 hdet
  have if₂ : (fderiv ℝ f u ∘L ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ)).IsInvertible := by
    rw [hD]
    refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := LinearMap.toContinuousLinearMap (Matrix.toLin' (J k₀ (e k₀))⁻¹)) ?_ ?_
    · ext x : 1
      simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit]
    · ext x : 1
      simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit]
  have hfu : f u = 0 := he.self_of_nhds
  have htend : Tendsto (fun k => (k, e k)) (𝓝 k₀) (𝓝 u) :=
    (continuousAt_id.prodMk hec).tendsto
  have heq : ∀ᶠ k in 𝓝 k₀, cdf.implicitFunction one_ne_zero if₂ k = e k := by
    filter_upwards [htend.eventually (cdf.eventually_apply_eq_iff_implicitFunction one_ne_zero if₂),
      he] with k hk hek
    exact hk.1 (by rw [hfu]; exact hek)
  have hcd : ContDiffAt ℝ 1 e k₀ :=
    (cdf.contDiffAt_implicitFunction one_ne_zero if₂).congr_of_eventuallyEq
      (heq.mono fun _ h => h.symm)
  exact hcd.eventually (by simp)

end Spectral


section Main
open Polynomial

private lemma contDiffAt_coeffs {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {k : ℝ}
    (hA : ∀ i j, ContDiffAt ℝ 1 (fun k => A k i j) k) :
    ContDiffAt ℝ 1 (fun k => (A k).charpoly.coeff 2) k ∧
      ContDiffAt ℝ 1 (fun k => (A k).charpoly.coeff 1) k ∧
      ContDiffAt ℝ 1 (fun k => (A k).charpoly.coeff 0) k := by
  have e2 : (fun k => (A k).charpoly.coeff 2) = fun k => -(A k 0 0 + A k 1 1 + A k 2 2) :=
    funext fun k => by rw [(charpoly_coeff_fin_three _).1, trace_fin_three]
  have e1 : (fun k => (A k).charpoly.coeff 1) = fun k => A k 0 0 * A k 1 1 - A k 0 1 * A k 1 0 +
      (A k 0 0 * A k 2 2 - A k 0 2 * A k 2 0) + (A k 1 1 * A k 2 2 - A k 1 2 * A k 2 1) :=
    funext fun k => (charpoly_coeff_fin_three _).2.1
  have e0 : (fun k => (A k).charpoly.coeff 0) = fun k => -(A k 0 0 * A k 1 1 * A k 2 2 -
      A k 0 0 * A k 1 2 * A k 2 1 - A k 0 1 * A k 1 0 * A k 2 2 + A k 0 1 * A k 1 2 * A k 2 0 +
      A k 0 2 * A k 1 0 * A k 2 1 - A k 0 2 * A k 1 1 * A k 2 0) :=
    funext fun k => by rw [(charpoly_coeff_fin_three _).2.2, det_fin_three]
  rw [e2, e1, e0]
  have h00 := hA 0 0; have h01 := hA 0 1; have h02 := hA 0 2
  have h10 := hA 1 0; have h11 := hA 1 1; have h12 := hA 1 2
  have h20 := hA 2 0; have h21 := hA 2 1; have h22 := hA 2 2
  exact ⟨by fun_prop, by fun_prop, by fun_prop⟩

private lemma continuousAt_matrix {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {k : ℝ}
    (hA : ∀ i j, ContinuousAt (fun k => A k i j) k) : ContinuousAt A k :=
  continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => hA i j


private lemma continuousAt_mulVec' {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {w : ℝ → Fin 3 → ℝ} {k : ℝ}
    (hA : ∀ i j, ContinuousAt (fun k => A k i j) k) (hw : ContinuousAt w k) :
    ContinuousAt (fun k => A k *ᵥ w k) k := by
  refine continuousAt_pi.2 fun i => ?_
  simp only [mulVec, dotProduct, Fin.sum_univ_three]
  have hw' : ∀ j, ContinuousAt (fun k => w k j) k := fun j =>
    (continuous_apply j).continuousAt.comp hw
  exact (((hA i 0).mul (hw' 0)).add ((hA i 1).mul (hw' 1))).add ((hA i 2).mul (hw' 2))

private lemma exists_real_factorization {c₂ c₁ c₀ : ℝ → ℝ} {k₀ : ℝ}
    (hc₂ : ContDiffAt ℝ 1 c₂ k₀) (hc₁ : ContDiffAt ℝ 1 c₁ k₀) (hc₀ : ContDiffAt ℝ 1 c₀ k₀)
    (h₁ : 0 < c₁ k₀) (h : c₂ k₀ * c₁ k₀ = c₀ k₀) :
    ∃ l α ω : ℝ → ℝ, ∃ α' ω' : ℝ,
      (∀ᶠ k in 𝓝 k₀, ContinuousAt l k ∧ ContinuousAt α k ∧ ContinuousAt ω k ∧ 0 < ω k ∧
        c₂ k = -l k - 2 * α k ∧ c₁ k = (α k ^ 2 + ω k ^ 2) + 2 * α k * l k ∧
        c₀ k = -l k * (α k ^ 2 + ω k ^ 2)) ∧
      l k₀ = -c₂ k₀ ∧ α k₀ = 0 ∧ ω k₀ = √(c₁ k₀) ∧ HasDerivAt α α' k₀ ∧ HasDerivAt ω ω' k₀ ∧
      ∀ d, HasDerivAt (fun k => c₂ k * c₁ k - c₀ k) d k₀ →
        α' * (2 * (c₂ k₀ ^ 2 + c₁ k₀)) = -d := by
  obtain ⟨l, hl, hl₀, hroot⟩ := exists_root_curve hc₂ hc₁ hc₀ h₁ h
  set α : ℝ → ℝ := fun k => -(c₂ k + l k) / 2 with hαd
  set s : ℝ → ℝ := fun k => c₁ k + c₂ k * l k + l k ^ 2 with hsd
  set ω : ℝ → ℝ := fun k => √(s k - α k ^ 2) with hωd
  have hα₀ : α k₀ = 0 := by simp [hαd, hl₀]
  have hs₀ : s k₀ = c₁ k₀ := by simp only [hsd, hl₀]; ring
  have hev : ∀ᶠ k in 𝓝 k₀, ContDiffAt ℝ 1 l k ∧ ContDiffAt ℝ 1 c₂ k ∧ ContDiffAt ℝ 1 c₁ k :=
    (hl.eventually (by simp)).and ((hc₂.eventually (by simp)).and (hc₁.eventually (by simp)))
  have hcs : ∀ k, ContDiffAt ℝ 1 l k → ContDiffAt ℝ 1 c₂ k → ContDiffAt ℝ 1 c₁ k →
      ContinuousAt (fun k => s k - α k ^ 2) k := fun k h1 h2 h3 =>
    ((h3.continuousAt.add (h2.continuousAt.mul h1.continuousAt)).add (h1.continuousAt.pow 2)).sub
      ((((h2.continuousAt.add h1.continuousAt).neg).div_const 2).pow 2)
  have hpos : ∀ᶠ k in 𝓝 k₀, 0 < s k - α k ^ 2 := by
    have h0 : 0 < s k₀ - α k₀ ^ 2 := by rw [hα₀, hs₀]; simpa using h₁
    exact (hcs k₀ hl hc₂ hc₁).tendsto.eventually (lt_mem_nhds h0)
  have hd₂ := (hc₂.differentiableAt one_ne_zero).hasDerivAt
  have hd₁ := (hc₁.differentiableAt one_ne_zero).hasDerivAt
  have hd₀ := (hc₀.differentiableAt one_ne_zero).hasDerivAt
  have hdl := (hl.differentiableAt one_ne_zero).hasDerivAt
  have hrel := root_deriv_relation hd₂ hd₁ hd₀ hdl hroot
  have hα' : HasDerivAt α (-(deriv c₂ k₀ + deriv l k₀) / 2) k₀ :=
    ((hd₂.add hdl).neg).div_const 2
  have hs' : HasDerivAt s (deriv c₁ k₀ + (deriv c₂ k₀ * l k₀ + c₂ k₀ * deriv l k₀) +
      2 * l k₀ * deriv l k₀) k₀ := by
    have := (hd₁.add (hd₂.mul hdl)).add (hdl.pow 2)
    convert this using 1; simp
  have hsα : s k₀ - α k₀ ^ 2 ≠ 0 := by rw [hα₀, hs₀]; simpa using h₁.ne'
  have hω' := (hs'.sub (hα'.pow 2)).sqrt hsα
  refine ⟨l, α, ω, _, _, ?_, hl₀, hα₀, by simp [hωd, hα₀, hs₀], hα', hω', ?_⟩
  · filter_upwards [hev, hpos, hroot] with k hk hk' hk''
    obtain ⟨h1, h2, h3⟩ := hk
    have hωsq : ω k ^ 2 = s k - α k ^ 2 := Real.sq_sqrt hk'.le
    refine ⟨h1.continuousAt, ((h2.continuousAt.add h1.continuousAt).neg).div_const 2,
      (hcs k h1 h2 h3).sqrt, Real.sqrt_pos.2 hk', by simp only [hαd]; ring, ?_, ?_⟩
    · rw [hωsq]; simp only [hsd, hαd]; ring
    · rw [hωsq]; simp only [hsd, hαd]; linear_combination hk''
  · intro d hd
    have hceq := hd.unique ((hd₂.mul hd₁).sub hd₀)
    rw [hl₀] at hrel
    rw [hceq]
    linear_combination (-1 : ℝ) * hrel

private lemma exists_adapted_basis {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {l α ω : ℝ → ℝ} {k₀ : ℝ}
    (hev : ∀ᶠ k in 𝓝 k₀, (∀ i j, ContinuousAt (fun k => A k i j) k) ∧ ContinuousAt l k ∧
      ContinuousAt α k ∧
      ContinuousAt ω k ∧ 0 < ω k ∧ (A k).charpoly.coeff 2 = -l k - 2 * α k ∧
      (A k).charpoly.coeff 1 = (α k ^ 2 + ω k ^ 2) + 2 * α k * l k ∧
      (A k).charpoly.coeff 0 = -l k * (α k ^ 2 + ω k ^ 2))
    (hα₀ : α k₀ = 0) (hl₀ : l k₀ ≠ 0) :
    ∃ u v z : ℝ → Fin 3 → ℝ,
      (∀ᶠ k in 𝓝 k₀, ContinuousAt u k ∧ ContinuousAt v k ∧ ContinuousAt z k ∧
        A k *ᵥ u k = α k • u k + ω k • v k ∧ A k *ᵥ v k = α k • v k - ω k • u k ∧
        A k *ᵥ z k = l k • z k) ∧ LinearIndependent ℝ ![u k₀, v k₀, z k₀] := by
  obtain ⟨-, -, -, -, hω₀, h2₀, -, -⟩ := hev.self_of_nhds
  have htr : (A k₀).trace = l k₀ := by
    have := (charpoly_coeff_fin_three (A k₀)).1
    rw [h2₀, hα₀] at this; linarith
  obtain ⟨u₀, hu₀⟩ := exists_mulVec_ne_zero (sub_smul_one_ne_zero htr hl₀)
  obtain ⟨z₀, hz₀⟩ := exists_mulVec_ne_zero (sq_add_smul_one_ne_zero (A k₀) hω₀.ne')
  set u : ℝ → Fin 3 → ℝ := fun k => (A k - l k • 1) *ᵥ u₀ with hud
  set z : ℝ → Fin 3 → ℝ := fun k =>
    (A k * A k - (2 * α k) • A k + (α k ^ 2 + ω k ^ 2) • 1) *ᵥ z₀ with hzd
  set v : ℝ → Fin 3 → ℝ := fun k => (ω k)⁻¹ • (A k *ᵥ u k - α k • u k) with hvd
  have hrels : ∀ k, 0 < ω k → (A k).charpoly.coeff 2 = -l k - 2 * α k →
      (A k).charpoly.coeff 1 = (α k ^ 2 + ω k ^ 2) + 2 * α k * l k →
      (A k).charpoly.coeff 0 = -l k * (α k ^ 2 + ω k ^ 2) →
      A k *ᵥ u k = α k • u k + ω k • v k ∧ A k *ᵥ v k = α k • v k - ω k • u k ∧
        A k *ᵥ z k = l k • z k := by
    intro k hω e2 e1 e0
    exact mulVec_relations (A k) e2 e1 e0 (by ring) hω.ne' u₀ z₀
  refine ⟨u, v, z, ?_, ?_⟩
  · filter_upwards [hev] with k hk
    obtain ⟨hA, hl, hα, hω, hωpos, e2, e1, e0⟩ := hk
    have hu : ContinuousAt u k := by
      have e : u = fun k => A k *ᵥ u₀ - l k • u₀ := by
        funext k; simp only [hud, sub_mulVec, smul_mulVec, one_mulVec]
      rw [e]
      exact (continuousAt_mulVec' hA continuousAt_const).sub (hl.smul continuousAt_const)
    have hz : ContinuousAt z k := by
      have e : z = fun k => A k *ᵥ (A k *ᵥ z₀) - (2 * α k) • (A k *ᵥ z₀) +
          (α k ^ 2 + ω k ^ 2) • z₀ := by
        funext k
        simp only [hzd, add_mulVec, sub_mulVec, ← mulVec_mulVec, smul_mulVec, one_mulVec]
      have hAz : ContinuousAt (fun k => A k *ᵥ z₀) k := continuousAt_mulVec' hA continuousAt_const
      have hAAz : ContinuousAt (fun k => A k *ᵥ (A k *ᵥ z₀)) k := continuousAt_mulVec' hA hAz
      rw [e]
      exact (hAAz.sub ((continuousAt_const.mul hα).smul hAz)).add
        (((hα.pow 2).add (hω.pow 2)).smul continuousAt_const)
    have hv : ContinuousAt v k := by
      have hAu : ContinuousAt (fun k => A k *ᵥ u k) k := continuousAt_mulVec' hA hu
      exact (hω.inv₀ hωpos.ne').smul (hAu.sub (hα.smul hu))
    exact ⟨hu, hv, hz, hrels k hωpos e2 e1 e0⟩
  · obtain ⟨-, -, -, -, hω₀, e2, e1, e0⟩ := hev.self_of_nhds
    obtain ⟨hAu₀, hAv₀, hAz₀⟩ := hrels k₀ hω₀ e2 e1 e0
    refine linearIndependent_of_rot hω₀.ne' hu₀ ?_
      (by rw [hAu₀, hα₀, zero_smul, zero_add]) (by rw [hAv₀, hα₀, zero_smul, zero_sub]) hAz₀
    simp only [hzd, hα₀]
    simpa using hz₀

/-- **Hopf bifurcation on `ℝ³`.** Let `F : ℝ × ℝ³ → ℝ³` be `C¹` on an open set `U`, let the
matrix `J(μ, x)` be the derivative of `F(μ, ·)` at `x` for `(μ, x) ∈ U`, with entries `C¹` on `U`,
and let `e : ℝ → ℝ³` be continuous at `μ₀`, with `(μ₀, e(μ₀)) ∈ U` and `F(μ, e(μ)) = 0` for all
`μ` near `μ₀`. Write the characteristic polynomial of `J(μ, e(μ))` as
`λ³ + Ψ₁(μ) λ² + Ψ₂(μ) λ + Ψ₃(μ)`. If `Ψ₁(μ₀) ≠ 0`, `Ψ₂(μ₀) > 0`, `Ψ₁(μ₀) Ψ₂(μ₀) = Ψ₃(μ₀)`
and `Ψ₁ Ψ₂ - Ψ₃` has a nonzero derivative `c` at `μ₀`, then for every `ε > 0` there are a
parameter `μ` with `|μ - μ₀| < ε`, a period `T > 0` with `|T - 2π / √Ψ₂(μ₀)| < ε` and a solution
`γ` of `γ' = F(μ, γ)` on all of `ℝ` that is `T`-periodic, not constant, and stays within `ε` of
`e(μ₀)` in the maximum distance.

At `μ₀` the eigenvalues of `J(μ₀, e(μ₀))` are `-Ψ₁(μ₀)` and `±i √Ψ₂(μ₀)`, and `c ≠ 0` says that
the real part of the eigenvalue curve through `i √Ψ₂(μ₀)` has a nonzero derivative at `μ₀`.

Proof: in the coordinates `x = e(μ) + r y`, the return map `y(0) ↦ y(T) - y(0)`, as a function
of `μ`, of `T` and of one coordinate of `y(0)`, has at `r = 0` a zero at `(μ₀, 2π / √Ψ₂(μ₀))`
with invertible derivative, because `c ≠ 0`. Brouwer's fixed-point theorem gives it a zero for
every small `r > 0`, and the solution through that zero is periodic.

Source: derived here. -/
theorem hopf_bifurcation_fin_three {F : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ}
    {J : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {U : Set (ℝ × (Fin 3 → ℝ))}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 3 → ℝ) => F q.1 q.2) U)
    (hJ : ∀ q ∈ U, HasFDerivAt (F q.1)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (J q.1 q.2))) q.2)
    (hJc : ∀ i j, ContDiffOn ℝ 1 (fun q : ℝ × (Fin 3 → ℝ) => J q.1 q.2 i j) U)
    {k₀ : ℝ} {e : ℝ → Fin 3 → ℝ} (hU₀ : (k₀, e k₀) ∈ U) (he : ∀ᶠ k in 𝓝 k₀, F k (e k) = 0)
    (hec : ContinuousAt e k₀) (h₂ : (J k₀ (e k₀)).charpoly.coeff 2 ≠ 0)
    (h₁ : 0 < (J k₀ (e k₀)).charpoly.coeff 1)
    (h : (J k₀ (e k₀)).charpoly.coeff 2 * (J k₀ (e k₀)).charpoly.coeff 1 =
      (J k₀ (e k₀)).charpoly.coeff 0) {c : ℝ} (hc : c ≠ 0)
    (htrans : HasDerivAt (fun k => (J k (e k)).charpoly.coeff 2 * (J k (e k)).charpoly.coeff 1 -
      (J k (e k)).charpoly.coeff 0) c k₀) :
    ∀ ε > 0, ∃ k T : ℝ, ∃ γ : ℝ → Fin 3 → ℝ, |k - k₀| < ε ∧ 0 < T ∧
      |T - 2 * Real.pi / √((J k₀ (e k₀)).charpoly.coeff 1)| < ε ∧
      (∀ t, HasDerivAt γ (F k (γ t)) t) ∧ (∀ t, γ (t + T) = γ t) ∧ (∃ t, γ t ≠ γ 0) ∧
      ∀ t, dist (γ t) (e k₀) < ε := by
  have hdet : (J k₀ (e k₀)).det ≠ 0 := by
    have := (charpoly_coeff_fin_three (J k₀ (e k₀))).2.2
    intro h0
    rw [h0, neg_zero] at this
    exact (mul_ne_zero h₂ h₁.ne') (h.trans this)
  have hbr := eventually_contDiffAt_branch hU hF hJ hU₀ he hec hdet
  have hUe : ∀ᶠ k in 𝓝 k₀, (k, e k) ∈ U :=
    (continuousAt_id.prodMk hec).preimage_mem_nhds (hU.mem_nhds hU₀)
  have hAent : ∀ᶠ k in 𝓝 k₀, ∀ i j, ContDiffAt ℝ 1 (fun k => J k (e k) i j) k := by
    filter_upwards [hbr, hUe] with k hk hkU
    intro i j
    have h1 : ContDiffAt ℝ 1 (fun q : ℝ × (Fin 3 → ℝ) => J q.1 q.2 i j) (k, e k) :=
      (hJc i j).contDiffAt (hU.mem_nhds hkU)
    exact h1.comp k (contDiffAt_id.prodMk hk)
  obtain ⟨hc₂, hc₁, hc₀⟩ := contDiffAt_coeffs hAent.self_of_nhds
  obtain ⟨l, α, ω, α', ω', hfac, hl₀, hα₀, hω₀, hα', hω', hαd⟩ :=
    exists_real_factorization hc₂ hc₁ hc₀ h₁ h
  have hα'0 : α' ≠ 0 := by
    intro h0
    have := hαd c htrans
    rw [h0, zero_mul] at this
    exact hc (by linarith)
  have hl₀ne : l k₀ ≠ 0 := by rw [hl₀]; exact neg_ne_zero.2 h₂
  obtain ⟨u, v, z, hbasis, hind⟩ := exists_adapted_basis (A := fun k => J k (e k))
    (hAent.and hfac |>.mono fun k ⟨hAk, hl, hα, hω, hωpos, e2, e1, e0⟩ =>
      ⟨fun i j => (hAk i j).continuousAt, hl, hα, hω, hωpos, e2, e1, e0⟩)
    hα₀ hl₀ne
  have hev := ((hUe.and he).and hbr).and (hfac.and hbasis)
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hIcc : ∀ k ∈ Icc (k₀ - ε₀ / 2) (k₀ + ε₀ / 2), k ∈ ball k₀ ε₀ := by
    intro k hk
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hk.1, hk.2]
  have hJc' : ContinuousOn (fun q : ℝ × (Fin 3 → ℝ) => J q.1 q.2) U :=
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => (hJc i j).continuousOn
  have hω₀pos : 0 < ω k₀ := by rw [hω₀]; exact Real.sqrt_pos.2 h₁
  have key := exists_periodic_of_adapted (F := F) (J := J) hU hJ hJc' (half_pos hε₀)
    (e := e) (fun k hk => (hball k (hIcc k hk)).1.2.continuousAt.continuousWithinAt)
    (fun k hk => (hball k (hIcc k hk)).1.1.1) (fun k hk => (hball k (hIcc k hk)).1.1.2)
    (α := α) (ω := ω) (l := l) (u := u) (v := v) (z := z)
    (fun k hk => (hball k (hIcc k hk)).2.1.2.1.continuousWithinAt)
    (fun k hk => (hball k (hIcc k hk)).2.1.1.continuousWithinAt)
    (fun k hk => (hball k (hIcc k hk)).2.2.1.continuousWithinAt)
    (fun k hk => (hball k (hIcc k hk)).2.2.2.1.continuousWithinAt)
    (fun k hk => (hball k (hIcc k hk)).2.2.2.2.1.continuousWithinAt)
    (fun k hk => (hball k (hIcc k hk)).2.2.2.2.2.1)
    (fun k hk => (hball k (hIcc k hk)).2.2.2.2.2.2.1)
    (fun k hk => (hball k (hIcc k hk)).2.2.2.2.2.2.2)
    hα₀ hω₀pos hl₀ne hα' hα'0 hω' hind
  rw [hω₀] at key
  exact key

private lemma isRoot_map_charpoly_iff (M : Matrix (Fin 3) (Fin 3) ℝ) (z : ℂ) :
    (M.charpoly.map Complex.ofRealHom).IsRoot z ↔
      z ^ 3 + (M.charpoly.coeff 2 : ℂ) * z ^ 2 + (M.charpoly.coeff 1 : ℂ) * z +
        (M.charpoly.coeff 0 : ℂ) = 0 := by
  obtain ⟨h2, h1, h0⟩ := charpoly_coeff_fin_three M
  rw [h2, h1, h0, Polynomial.IsRoot, charpoly_fin_three]
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Complex.ofRealHom_eq_coe]
  push_cast
  constructor <;> intro h <;> linear_combination h

/-- **Hopf bifurcation on `ℝ³`, for a curve of eigenvalues.** Let `F : ℝ × ℝ³ → ℝ³` be `C^∞`
on an open set `U` containing `(μ₀, x_e(μ₀))`, let `x_e` be continuous at `μ₀` with
`F(μ, x_e(μ)) = 0` for all `μ` near `μ₀`, and let `ω₀ > 0`. Suppose that every root with zero
real part of the characteristic polynomial (over `ℂ`) of the derivative of `F(μ₀, ·)` at
`x_e(μ₀)` is `iω₀` or `-iω₀`, and that `λ : ℝ → ℂ` is a curve such that `λ(μ)` is a root of the
characteristic polynomial of the derivative of `F(μ, ·)` at `x_e(μ)` for all `μ` near `μ₀`,
`λ(μ₀) = iω₀`, and `λ` has derivative `λ'` at `μ₀` with `Re λ' ≠ 0`. Then for every `ε > 0`
there are a parameter `μ` with `|μ - μ₀| < ε`, a period `T > 0` with `|T - 2π / ω₀| < ε` and a
solution `γ` of `γ' = F(μ, γ)` on all of `ℝ` that is `T`-periodic, not constant, and stays within
`ε` of `x_e(μ₀)` in the maximum distance.

The root `iω₀` is not assumed simple: for a real `3 × 3` matrix this follows from the other
hypotheses.

Proof: `hopf_bifurcation_fin_three`. Writing the characteristic polynomial at `x_e(μ)` as
`λ³ + Ψ₁(μ) λ² + Ψ₂(μ) λ + Ψ₃(μ)`, the root `iω₀` gives `Ψ₂(μ₀) = ω₀²` and
`Ψ₃(μ₀) = Ψ₁(μ₀) ω₀²`, and the hypothesis on the imaginary axis excludes the root `0`, so
`Ψ₁(μ₀) ≠ 0`. Near `μ₀` the curve `λ` is the root of the characteristic polynomial near `iω₀`,
whose real part has derivative `-(Ψ₁ Ψ₂ - Ψ₃)'(μ₀) / (2 (Ψ₁(μ₀)² + Ψ₂(μ₀)))` at `μ₀`; so
`Re λ' ≠ 0` gives `(Ψ₁ Ψ₂ - Ψ₃)'(μ₀) ≠ 0`.

Source: derived here. -/
theorem hopf_bifurcation_fin_three_of_root (F : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (U : Set (ℝ × (Fin 3 → ℝ))) (xe : ℝ → Fin 3 → ℝ) (lam : ℝ → ℂ) (lam' : ℂ) (μ₀ ω₀ : ℝ)
    (hU : IsOpen U) (hmem : (μ₀, xe μ₀) ∈ U)
    (hF : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q : ℝ × (Fin 3 → ℝ) => F q.1 q.2) U)
    (hxe : ContinuousAt xe μ₀) (heq : ∀ᶠ μ in 𝓝 μ₀, F μ (xe μ) = 0) (hω₀ : 0 < ω₀)
    (him : ∀ z, ((LinearMap.toMatrix' (fderiv ℝ (F μ₀) (xe μ₀) :
        (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ)).charpoly.map Complex.ofRealHom).IsRoot z → z.re = 0 →
      z = (ω₀ : ℂ) * Complex.I ∨ z = -((ω₀ : ℂ) * Complex.I))
    (hlam : ∀ᶠ μ in 𝓝 μ₀, ((LinearMap.toMatrix' (fderiv ℝ (F μ) (xe μ) :
        (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ)).charpoly.map Complex.ofRealHom).IsRoot (lam μ))
    (hlam₀ : lam μ₀ = (ω₀ : ℂ) * Complex.I) (hder : HasDerivAt lam lam' μ₀) (hre : lam'.re ≠ 0) :
    ∀ ε > 0, ∃ μ T : ℝ, ∃ γ : ℝ → Fin 3 → ℝ, |μ - μ₀| < ε ∧ 0 < T ∧
      |T - 2 * Real.pi / ω₀| < ε ∧ (∀ t, HasDerivAt γ (F μ (γ t)) t) ∧
      (∀ t, γ (t + T) = γ t) ∧ (∃ t, γ t ≠ γ 0) ∧ ∀ t, dist (γ t) (xe μ₀) < ε := by
  set J : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun μ x =>
    LinearMap.toMatrix' (fderiv ℝ (F μ) x : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ) with hJdef
  have hF1 : ContDiffOn ℝ 1 (fun q : ℝ × (Fin 3 → ℝ) => F q.1 q.2) U :=
    hF.of_le (by exact_mod_cast le_top)
  have hdiff : ∀ q ∈ U, HasFDerivAt (F q.1) (fderiv ℝ (fun q : ℝ × (Fin 3 → ℝ) => F q.1 q.2) q ∘L
      ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ)) q.2 := by
    rintro ⟨k, x⟩ hq
    have h := ((hF1.contDiffAt (hU.mem_nhds hq)).differentiableAt one_ne_zero).hasFDerivAt
    exact h.comp x (hasFDerivAt_prodMk_right k x)
  have hJ : ∀ q ∈ U, HasFDerivAt (F q.1)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (J q.1 q.2))) q.2 := by
    intro q hq
    have : LinearMap.toContinuousLinearMap (Matrix.toLin' (J q.1 q.2)) =
        fderiv ℝ (F q.1) q.2 := by
      ext x : 1
      simp [hJdef, Matrix.toLin'_toMatrix']
    rw [this]
    exact (hdiff q hq).differentiableAt.hasFDerivAt
  have hJc : ∀ i j, ContDiffOn ℝ 1 (fun q : ℝ × (Fin 3 → ℝ) => J q.1 q.2 i j) U := by
    intro i j
    have hFd : ContDiffOn ℝ 1 (fun q => fderiv ℝ (fun q : ℝ × (Fin 3 → ℝ) => F q.1 q.2) q) U :=
      hF.fderiv_of_isOpen hU (by simp)
    have h1 := (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).comp_contDiffOn
      (hFd.clm_apply (contDiffOn_const (c := ((0 : ℝ), (Pi.single j 1 : Fin 3 → ℝ)))))
    refine h1.congr fun q hq => ?_
    simp only [hJdef, LinearMap.toMatrix'_apply, Function.comp_apply, (hdiff q hq).fderiv]
    simp
  -- the coefficients at `μ₀`
  have hroot0 : ((J μ₀ (xe μ₀)).charpoly.map Complex.ofRealHom).IsRoot ((ω₀ : ℂ) * Complex.I) := by
    have := hlam.self_of_nhds; rwa [hlam₀] at this
  have hroot := (isRoot_map_charpoly_iff (J μ₀ (xe μ₀)) _).1 hroot0
  set c₂ := (J μ₀ (xe μ₀)).charpoly.coeff 2 with hc₂def
  set c₁ := (J μ₀ (xe μ₀)).charpoly.coeff 1 with hc₁def
  set c₀ := (J μ₀ (xe μ₀)).charpoly.coeff 0 with hc₀def
  have hre0 := congrArg Complex.re hroot
  have him0 := congrArg Complex.im hroot
  simp only [pow_succ, pow_zero, one_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, Complex.mul_im,
    add_zero, zero_sub, zero_mul, mul_neg, sub_zero, zero_add, Complex.zero_re, Complex.add_im,
    neg_mul, neg_zero, Complex.zero_im] at hre0 him0
  have hc₁ : c₁ = ω₀ ^ 2 := by
    have : ω₀ * (c₁ - ω₀ ^ 2) = 0 := by linear_combination him0
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hω₀.ne'
    · linarith
  have hc₀ : c₀ = c₂ * ω₀ ^ 2 := by linear_combination hre0
  have hc₂ : c₂ ≠ 0 := by
    intro h0
    have hz : ((J μ₀ (xe μ₀)).charpoly.map Complex.ofRealHom).IsRoot 0 := by
      rw [isRoot_map_charpoly_iff, ← hc₀def, hc₀, h0]; simp
    rcases him 0 hz rfl with h | h
    · have := congrArg Complex.im h; simp at this; linarith
    · have := congrArg Complex.im h; simp at this; linarith
  have h₁ : 0 < c₁ := by rw [hc₁]; positivity
  have h : c₂ * c₁ = c₀ := by rw [hc₀, hc₁]
  -- regularity along the branch
  have hdet : (J μ₀ (xe μ₀)).det ≠ 0 := by
    have := (charpoly_coeff_fin_three (J μ₀ (xe μ₀))).2.2
    intro h0
    rw [h0, neg_zero, ← hc₀def, hc₀] at this
    exact mul_ne_zero hc₂ (pow_ne_zero 2 hω₀.ne') this
  have hbr := eventually_contDiffAt_branch hU hF1 hJ hmem heq hxe hdet
  have hUe : ∀ᶠ k in 𝓝 μ₀, (k, xe k) ∈ U :=
    (continuousAt_id.prodMk hxe).preimage_mem_nhds (hU.mem_nhds hmem)
  have hAent : ∀ᶠ k in 𝓝 μ₀, ∀ i j, ContDiffAt ℝ 1 (fun k => J k (xe k) i j) k := by
    filter_upwards [hbr, hUe] with k hk hkU
    intro i j
    have h1 : ContDiffAt ℝ 1 (fun q : ℝ × (Fin 3 → ℝ) => J q.1 q.2 i j) (k, xe k) :=
      (hJc i j).contDiffAt (hU.mem_nhds hkU)
    exact h1.comp k (contDiffAt_id.prodMk hk)
  obtain ⟨hd₂, hd₁, hd₀⟩ := contDiffAt_coeffs hAent.self_of_nhds
  obtain ⟨l, α, ω, α', ω', hfac, -, hα₀, hω₀', hα', hω', hαd⟩ :=
    exists_real_factorization hd₂ hd₁ hd₀ h₁ h
  have hd := ((hd₂.differentiableAt one_ne_zero).hasDerivAt.mul
    (hd₁.differentiableAt one_ne_zero).hasDerivAt).sub
    (hd₀.differentiableAt one_ne_zero).hasDerivAt
  -- the eigenvalue curve is `α + i ω`
  have hlamc : ∀ᶠ μ in 𝓝 μ₀, ‖lam μ - (ω₀ : ℂ) * Complex.I‖ < ω₀ / 2 := by
    have := hder.continuousAt.tendsto
    rw [hlam₀] at this
    exact (tendsto_iff_norm_sub_tendsto_zero.1 this).eventually (gt_mem_nhds (by positivity))
  have hlameq : lam =ᶠ[𝓝 μ₀] fun μ => (α μ : ℂ) + (ω μ : ℂ) * Complex.I := by
    filter_upwards [hlam, hfac, hlamc] with μ hμ hfμ hcμ
    obtain ⟨-, -, -, hωpos, e2, e1, e0⟩ := hfμ
    have hcub := (isRoot_map_charpoly_iff _ _).1 hμ
    rw [e2, e1, e0] at hcub
    push_cast at hcub
    have hfac3 : (lam μ - l μ) * (lam μ - ((α μ : ℂ) + (ω μ : ℂ) * Complex.I)) *
        (lam μ - ((α μ : ℂ) - (ω μ : ℂ) * Complex.I)) = 0 := by
      linear_combination hcub - ((lam μ - l μ) * (ω μ : ℂ) ^ 2) * Complex.I_sq
    rcases mul_eq_zero.1 hfac3 with h12 | h3
    · rcases mul_eq_zero.1 h12 with h1 | h2
      · exfalso
        rw [sub_eq_zero] at h1
        have := (Complex.abs_im_le_norm _).trans_lt hcμ
        rw [h1] at this
        simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_sub, abs_neg] at this
        rw [abs_of_pos hω₀] at this
        linarith
      · exact sub_eq_zero.1 h2
    · exfalso
      rw [sub_eq_zero] at h3
      have := (Complex.abs_im_le_norm _).trans_lt hcμ
      rw [h3] at this
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        mul_one, Complex.I_re, mul_zero, add_zero, zero_sub] at this
      rw [abs_of_neg (by linarith)] at this
      linarith
  have hαω : HasDerivAt (fun μ => (α μ : ℂ) + (ω μ : ℂ) * Complex.I)
      ((α' : ℂ) + (ω' : ℂ) * Complex.I) μ₀ :=
    hα'.ofReal_comp.add (hω'.ofReal_comp.mul_const Complex.I)
  have hlam' : lam' = (α' : ℂ) + (ω' : ℂ) * Complex.I :=
    hder.unique (hαω.congr_of_eventuallyEq hlameq)
  have hα'0 : α' ≠ 0 := by
    have := congrArg Complex.re hlam'
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] at this
    rw [← this]; exact hre
  have hd0 : deriv (fun k => (J k (xe k)).charpoly.coeff 2) μ₀ *
      (J μ₀ (xe μ₀)).charpoly.coeff 1 + (J μ₀ (xe μ₀)).charpoly.coeff 2 *
      deriv (fun k => (J k (xe k)).charpoly.coeff 1) μ₀ -
      deriv (fun k => (J k (xe k)).charpoly.coeff 0) μ₀ ≠ 0 := by
    intro h0
    have := hαd _ hd
    rw [h0, neg_zero] at this
    rcases mul_eq_zero.1 this with h' | h'
    · exact hα'0 h'
    · have : 0 < 2 * (c₂ ^ 2 + c₁) := by positivity
      linarith
  intro ε hε
  have key := hopf_bifurcation_fin_three (F := F) (J := J) hU hF1 hJ hJc hmem heq hxe hc₂ h₁ h
    hd0 hd ε hε
  rw [← hc₁def, hc₁, Real.sqrt_sq hω₀.le] at key
  exact key

end Main

end MathlibExt.Analysis.ODE.HopfBifurcationFinThree
