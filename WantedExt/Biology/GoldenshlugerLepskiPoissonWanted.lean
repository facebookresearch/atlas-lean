/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Process.PoissonProcess
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Algebra.Order.Floor.Ring

/-! # Goldenshluger–Lepski estimation of a Poisson intensity -/

@[expose] public section

namespace WantedExt.Biology.GoldenshlugerLepskiPoissonWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Convolution

/-- The real value of the finite `Lᵖ` norm used in the oracle and penalty. -/
noncomputable def lpNorm (f : ℝ → ℝ) (p : ℝ≥0∞) : ℝ :=
  (eLpNorm f p volume).toReal

/-- The rescaled kernel `K_h(x) = K(x / h) / h`. -/
noncomputable def scaledKernel (K : ℝ → ℝ) (h : ℝ) (x : ℝ) : ℝ := K (x / h) / h

/-- Cumulative intensity `Λ(t) = max(0, ∫_{[0, t]} λ(x) dx)` for `t ≥ 0`, used as a deterministic
change of time of a unit-rate process. -/
noncomputable def cumulativeIntensity (intensity : ℝ → ℝ) (t : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal (∫ x in Set.Icc 0 (t : ℝ), intensity x)

/-- Independent Poisson observations on `[0, Tmax]`, represented by finite lists of spike times.
The clocks use the existing homogeneous `IsPoissonProcess`; cumulative intensity supplies
inhomogeneous time. Superposition is the sum of the observations, as in `IsPoissonProcess.add`.
Only the first `count i ω` entries of each list are observed. -/
def PoissonObservations {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (n : ℕ) (intensity : ℝ → ℝ) (Tmax : ℝ)
    (clock : Fin n → ℝ≥0 → Ω → ℕ) (count : Fin n → Ω → ℕ)
    (spike : Fin n → ℕ → Ω → ℝ) : Prop :=
  (∀ i, IsPoissonProcess (clock i) 1 P) ∧
    iIndepFun (fun i ω t ↦ clock i t ω) P ∧
    ∀ i, Measurable (count i) ∧ (∀ j, Measurable (spike i j)) ∧
      ∀ᵐ ω ∂P,
        (∀ j < count i ω, spike i j ω ∈ Set.Icc 0 Tmax) ∧
        ∀ t : ℝ≥0,
          ((Finset.range (count i ω)).filter fun j ↦ spike i j ω ≤ (t : ℝ)).card =
            clock i (cumulativeIntensity intensity t) ω

/-- Total number of points in the superposed observation on `[0, Tmax]`. -/
def totalCount {Ω : Type*} {n : ℕ} (count : Fin n → Ω → ℕ) (ω : Ω) : ℕ :=
  ∑ i, count i ω

/-- Kernel estimate from the superposition of the `n` observations: `(1 / n) Σ_T K_h(x - T)`,
summed over all observed points `T` of the `n` processes, with `K_h(y) = K(y / h) / h`
(the value is `0` when `n = 0`). -/
noncomputable def kernelEstimate {Ω : Type*} {n : ℕ} (K : ℝ → ℝ)
    (count : Fin n → Ω → ℕ) (spike : Fin n → ℕ → Ω → ℝ)
    (h : ℝ) (ω : Ω) (x : ℝ) : ℝ :=
  (∑ i, ∑ j ∈ Finset.range (count i ω), scaledKernel K h (x - spike i j ω)) / n

/-- The random Goldenshluger–Lepski penalty `pen(h) = (1 + η)(1 + ‖K‖₁)‖K‖₂ √N / (n √h)`, where `N`
is the total number of observed points of the `n` processes (the value is `0` when `n = 0` or
`h ≤ 0`). -/
noncomputable def penalty {Ω : Type*} {n : ℕ} (K : ℝ → ℝ) (η : ℝ)
    (count : Fin n → Ω → ℕ) (h : ℝ) (ω : Ω) : ℝ :=
  (1 + η) * (1 + lpNorm K 1) * lpNorm K 2 * Real.sqrt (totalCount count ω) /
    ((n : ℝ) * Real.sqrt h)

/-- For a finite family `H` of bandwidths, `A(h)` is the supremum over `h' ∈ H` of
`max(0, ‖K_h ⋆ λ̂_{h'} - λ̂_{h'}‖₂ - pen(h'))`, where `λ̂_{h'}` is the kernel estimate with
bandwidth `h'` and `pen` is the penalty: the positive part of the discrepancy between double
and single smoothing, minus the penalty (the value is `0` when `H` is empty). -/
noncomputable def discrepancy {Ω : Type*} {n : ℕ} (K : ℝ → ℝ) (η : ℝ)
    (H : Finset ℝ) (count : Fin n → Ω → ℕ) (spike : Fin n → ℕ → Ω → ℝ)
    (h : ℝ) (ω : Ω) : ℝ :=
  sSup {a | ∃ h' ∈ H,
    a = max 0 (lpNorm
      ((scaledKernel K h ⋆ kernelEstimate K count spike h' ω) -
        kernelEstimate K count spike h' ω) 2 - penalty K η count h' ω)}

/-- Any measurable tie-breaking rule that minimizes discrepancy plus penalty. -/
def IsGLSelector {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (K : ℝ → ℝ) (η : ℝ) (H : Finset ℝ) (count : Fin n → Ω → ℕ)
    (spike : Fin n → ℕ → Ω → ℝ) (hhat : Ω → ℝ) : Prop :=
  Measurable hhat ∧ ∀ᵐ ω ∂P, hhat ω ∈ H ∧ ∀ h ∈ H,
    discrepancy K η H count spike (hhat ω) ω + penalty K η count (hhat ω) ω ≤
      discrepancy K η H count spike h ω + penalty K η count h ω

/-- Squared `L²` risk, with its possible infinite value retained. -/
noncomputable def glRisk {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (K intensity : ℝ → ℝ) (count : Fin n → Ω → ℕ) (spike : Fin n → ℕ → Ω → ℝ)
    (hhat : Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, eLpNorm (kernelEstimate K count spike (hhat ω) ω - intensity) 2 volume ^ 2 ∂P

/-- Bias squared plus the variance term for a fixed bandwidth. -/
noncomputable def oracleValue (K intensity : ℝ → ℝ) (n : ℕ) (h : ℝ) : ℝ :=
  lpNorm ((scaledKernel K h ⋆ intensity) - intensity) 2 ^ 2 +
    lpNorm intensity 1 * lpNorm K 2 ^ 2 / ((n : ℝ) * h)

/-- The full grid of reciprocal integers bounded by `δ n`. -/
noncomputable def reciprocalGrid (δ : ℝ) (n : ℕ) : Finset ℝ :=
  (Finset.Icc 1 (Nat.floor (δ * n))).image fun D : ℕ ↦ (D : ℝ)⁻¹

/-- Kernel order at least `r`: vanishing moments below `r` and a finite absolute `r`-th moment.
Normalization and `L¹ ∩ L²` membership are imposed in the theorem. -/
def KernelOrderAtLeast (K : ℝ → ℝ) (r : ℕ) : Prop :=
  Integrable (fun x ↦ |x| ^ r * |K x|) volume ∧
    ∀ j : ℕ, 0 < j → j < r → (∫ x, x ^ j * K x) = 0

/-- The distributional `r`-th derivative is represented by an `L²` function. Test functions are
smooth and compactly supported; this includes the classical Sobolev smoothness assumption. -/
def HasL2Derivative (intensity : ℝ → ℝ) (r : ℕ) : Prop :=
  ∃ g : ℝ → ℝ, MemLp g 2 volume ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      (∫ x, intensity x * iteratedDeriv r φ x) = (-1 : ℝ) ^ r * ∫ x, g x * φ x

/-- Existence of a measurable minimizing rule and a risk bound for every such rule, uniformly
over probability spaces and observations. -/
def UniformRiskBound (K intensity : ℝ → ℝ) (Tmax η : ℝ) (n : ℕ) (H : Finset ℝ)
    (bound : ℝ) : Prop :=
  ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (clock : Fin n → ℝ≥0 → Ω → ℕ) (count : Fin n → Ω → ℕ)
    (spike : Fin n → ℕ → Ω → ℝ),
    PoissonObservations P n intensity Tmax clock count spike →
    (∃ hhat : Ω → ℝ, IsGLSelector P K η H count spike hhat) ∧
      ∀ hhat : Ω → ℝ, IsGLSelector P K η H count spike hhat →
        glRisk P K intensity count spike hhat ≤ ENNReal.ofReal bound

/-- Goldenshluger–Lepski oracle inequality for estimation of a nonnegative Poisson intensity
from `n` independent observations, and its adaptive Sobolev-rate refinement.
The intensity is zero almost everywhere outside the finite observation window `[0, Tmax]`.
Kernels are measurable, normalized and in `L¹ ∩ L²`; intensities are in `L¹ ∩ L∞`.
Bandwidth families are finite, nonempty subsets of the reciprocal grid for `δ > 0`. Selectors use
the specified penalty with `η > 0`; a measurable minimizing tie-breaking rule exists, and the
bound holds for every such rule.

There are positive constants `C₁(‖K‖₁, η)` and
`C₂(δ, η, ‖K‖₁, ‖K‖₂, ‖intensity‖₁, ‖intensity‖∞)`, uniform in sample size,
kernel and intensity shapes,
window, bandwidth family and observation law, such that the risk is at most `C₁` times the
best bias-plus-variance value plus `C₂ / n`. For the full grid, a kernel of order at least
`r ≥ 1` with finite absolute `r`-th moment and an `L²` weak `r`-th derivative of the intensity
give a bound `C n^(-2r/(2r+1))`. The same selector is used for every `r`; its definition has
no smoothness parameter. Sample sizes for which the full grid is empty are excluded.
The nonnegative risk integral makes finiteness part of the conclusion.

Source: P. Reynaud-Bouret, V. Rivoirard, F. Grammont and C. Tuleau-Malot,
"Goodness-of-fit tests and nonparametric adaptive estimation for spike train analysis",
Journal of Mathematical Neuroscience 4 (2014), 3, Section 3.2.1, equations (11)–(13)
and Theorem 2, https://doi.org/10.1186/2190-8567-4-3. -/
public theorem_wanted gl_oracle_inequality_and_adaptive_rate :
  ∃ C₁ : ℝ → ℝ → ℝ, ∃ C₂ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ,
    ∀ (K : ℝ → ℝ) (η : ℝ) (hη : 0 < η) (hKmeas : Measurable K)
      (hK1 : MemLp K 1 volume) (hK2 : MemLp K 2 volume) (hKmass : (∫ x, K x) = 1)
      (δ : ℝ) (intensity : ℝ → ℝ) (Tmax : ℝ) (hδ : 0 < δ) (hTmax : 0 < Tmax)
      (hintensity1 : MemLp intensity 1 volume) (hintensityInf : MemLp intensity ∞ volume)
      (hintensitynonneg : ∀ᵐ x ∂volume, 0 ≤ intensity x)
      (hintensitysupport : ∀ᵐ x ∂volume, x ∉ Set.Icc 0 Tmax → intensity x = 0),
      let c₁ := C₁ (lpNorm K 1) η
      let c₂ := C₂ δ η (lpNorm K 1) (lpNorm K 2) (lpNorm intensity 1) (lpNorm intensity ∞)
      0 < c₁ ∧ 0 < c₂ ∧
        (∀ (n : ℕ) (hn : 0 < n) (H : Finset ℝ) (hH : H.Nonempty)
          (hgrid : H ⊆ reciprocalGrid δ n),
          UniformRiskBound K intensity Tmax η n H
            (c₁ * sInf {a | ∃ h ∈ H, a = oracleValue K intensity n h} + c₂ / n)) ∧
        ∀ (r : ℕ) (hr : 0 < r) (horder : KernelOrderAtLeast K r)
          (hsmooth : HasL2Derivative intensity r),
          ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 0 < n)
            (hgrid : (reciprocalGrid δ n).Nonempty),
            UniformRiskBound K intensity Tmax η n (reciprocalGrid δ n)
              (C * Real.rpow n (-(2 * (r : ℝ)) / (2 * (r : ℝ) + 1)))

end WantedExt.Biology.GoldenshlugerLepskiPoissonWanted
