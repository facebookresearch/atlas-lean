/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Signal and noise correlations in the two-photon state-space model

For `N` neurons, `T ≥ 1` frames and `L` repeated trials of a stimulus `s_t ∈ ℝ^M`, the
fluorescence `y ∈ ℝ^N`, calcium concentrations `z` and spikes `n ∈ {0,1}^N` satisfy
`y = A z + w` and `z_t = α z_{t-1} + n_t`, with `A ∈ ℝ^{N×N}`, `w` i.i.d. `N(0, Σw)` and
`0 ≤ α < 1`. Spikes are `Bernoulli(λ)` with logistic rates
`λ = exp(x + dᵀs) / (1 + exp(x + dᵀs))` driven by latent trial-dependent covariates
`x ~ N(μx, Σx)` and receptive-field kernels `d_j ∈ ℝ^M`. Repeated trials are independent.
The noise covariance is `Σx` and the signal covariance is `Σs = Dᵀ cov(s, s) D` with
`D = [d_1, …, d_N]`, where `cov` is the empirical covariance over the `T` frames (the
stimulus is a fixed, repeated sequence). When the diagonal entries of `Σs` and `Σx` are
positive, the signal and noise correlation matrices are their normalizations
`S_ij = Σs_ij / √(Σs_ii Σs_jj)` and `N_ij = Σx_ij / √(Σx_ii Σx_jj)`.

Sources: A. Rupasinghe, N. Francis, J. Liu, Z. Bowen, P. O. Kanold, B. Babadi,
"Direct extraction of signal and noise correlations from two-photon calcium imaging of
ensemble neuronal activity", eLife 10 (2021) e68046, Methods ("Proposed forward model"),
Theorem 1 and Appendix 2 (Lemmas 1–3), https://doi.org/10.7554/eLife.68046.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace WantedExt.Biology.Neuroscience.TwoPhotonCorrelationsWanted

open MeasureTheory ProbabilityTheory Matrix Finset

/-- Empirical mean `(1/T) ∑_t u_t` of `T` frames of vectors in `ℝ^d`. For `T = 0` this is
the junk value `0` by `x / 0 = 0`; the page uses `T ≥ 1` frames. -/
noncomputable def empiricalMean {T d : ℕ} (u : Fin T → (Fin d → ℝ)) : Fin d → ℝ :=
  fun j => (∑ t, u t j) / T

/-- Empirical covariance `cov(u, v) = (1/T) ∑_t (u_t - ū) (v_t - v̄)ᵀ` over `T` frames, as
a `d × e` matrix. For `T = 0` every entry is the junk value `0`; the page uses `T ≥ 1`.
Unlike the unbiased sample covariance (divisor `T - 1`), this uses the page's `1/T`. -/
noncomputable def empiricalCov {T d e : ℕ} (u : Fin T → (Fin d → ℝ))
    (v : Fin T → (Fin e → ℝ)) : Matrix (Fin d) (Fin e) ℝ :=
  Matrix.of fun i j =>
    (∑ t, (u t i - empiricalMean u i) * (v t j - empiricalMean v j)) / T

/-- Signal covariance `Σs = Dᵀ cov(s, s) D` for a fixed stimulus sequence `s` over `T`
frames and kernel matrix `D = [d_1, …, d_N]`: stimulus-locked variability enters the
spike rates through `Dᵀ s_t`. -/
noncomputable def signalCov {T M N : ℕ} (s : Fin T → (Fin M → ℝ))
    (D : Matrix (Fin M) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Dᵀ * empiricalCov s s * D

/-- Correlation normalization of a square matrix: `S_ij = Σ_ij / √(Σ_ii Σ_jj)`. On the
intended domain (positive diagonal entries) the denominators are positive reals; elsewhere
this is a totalized formula (`x / 0 = 0`, `√x = 0` for `x ≤ 0`). -/
noncomputable def correlationOf {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => C i j / Real.sqrt (C i i * C j j)

/-- Logistic spike rate `λ(u) = e^u / (1 + e^u)`; the page applies it to
`x^{(j)}_{t,l} + d_jᵀ s_t`. Always in `(0, 1)`. -/
noncomputable def spikeRate (u : ℝ) : ℝ := Real.exp u / (1 + Real.exp u)

/-- Forward model of two-photon calcium imaging (Rupasinghe et al. 2021, Methods). Frames
are indexed by `Fin T` (the page's `t = 1, …, T`), trials by `Fin L`, neurons by `Fin N`
and stimulus dimensions by `Fin M`. Fluorescence `y_{t,l}` is `N`-dimensional and the
observation matrix is `A ∈ ℝ^{N×N}` (the source's model). Calcium `z` is indexed by
`Fin (T + 1)`: `z 0` is the initial frame and `z t.succ` is frame `t + 1`. The stimulus
`s` is deterministic (a fixed, repeated sequence); `y`, `z`, `n`, `x`, `w` are random
variables on `(Ω, μ)`. The positive semidefiniteness of `Σw` and `Σx` is the source's
implicit condition for `w` and `x` to be genuinely Gaussian. -/
structure TwoPhotonForwardModel (N T L M : ℕ) (Ω : Type*) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] where
  /-- Fixed, repeated stimulus sequence `s_t ∈ ℝ^M` (not random). -/
  s : Fin T → (Fin M → ℝ)
  /-- Receptive-field kernel matrix `D = [d_1, …, d_N]`; column `j` is the kernel `d_j`
  of neuron `j`. -/
  D : Matrix (Fin M) (Fin N) ℝ
  /-- Fluorescence observation matrix, `A ∈ ℝ^{N×N}`. -/
  A : Matrix (Fin N) (Fin N) ℝ
  /-- Calcium decay factor. -/
  α : ℝ
  /-- `0 ≤ α < 1`. -/
  hα : 0 ≤ α ∧ α < 1
  /-- Observation-noise covariance. -/
  SigW : Matrix (Fin N) (Fin N) ℝ
  /-- Latent (noise) covariance. -/
  SigX : Matrix (Fin N) (Fin N) ℝ
  /-- Latent mean. -/
  μx : EuclideanSpace ℝ (Fin N)
  /-- `Σw` is a genuine covariance matrix. -/
  hw_psd : SigW.PosSemidef
  /-- `Σx` is a genuine covariance matrix. -/
  hx_psd : SigX.PosSemidef
  /-- Fluorescence traces over frames and trials. -/
  y : Fin T → Fin L → Ω → (Fin N → ℝ)
  /-- Calcium concentrations (`z 0` is the initial frame). -/
  z : Fin (T + 1) → Fin L → Ω → (Fin N → ℝ)
  /-- Spike indicators, valued in `{0, 1}`. -/
  n : Fin T → Fin L → Ω → (Fin N → ℝ)
  /-- Latent trial-dependent covariates. -/
  x : Fin T → Fin L → Ω → (Fin N → ℝ)
  /-- Observation noise. -/
  w : Fin T → Fin L → Ω → (Fin N → ℝ)
  /-- `y_{t,l} = A z_{t,l} + w_{t,l}`. -/
  fluor : ∀ (t : Fin T) (l : Fin L) (ω : Ω), y t l ω = A *ᵥ z t.succ l ω + w t l ω
  /-- `z_{t,l} = α z_{t-1,l} + n_{t,l}`. -/
  calcium : ∀ (t : Fin T) (l : Fin L) (ω : Ω),
    z t.succ l ω = α • z t.castSucc l ω + n t l ω
  /-- Spikes take values in `{0, 1}`. -/
  spikes_binary : ∀ (t : Fin T) (l : Fin L) (ω : Ω) (j : Fin N),
    n t l ω j = 0 ∨ n t l ω j = 1
  /-- `n^{(j)}_{t,l} ~ Bernoulli(λ^{(j)}_{t,l})`: conditionally on the latent input
  `x_{t,l}`, the mean spike equals the logistic rate at `x^{(j)}_{t,l} + d_jᵀ s_t`
  (for binary spikes, the conditional mean determines the conditional law). -/
  spike_mean : ∀ (t : Fin T) (l : Fin L) (j : Fin N),
    condExp (MeasurableSpace.comap (fun ω => x t l ω) inferInstance) μ
      (fun ω => n t l ω j) =ᵐ[μ]
      fun ω => spikeRate (x t l ω j + ((fun i => D i j) ⬝ᵥ s t))
  /-- `w_{t,l} ~ N(0, Σw)`, identically over frames and trials. -/
  noise_law : ∀ (i : Fin T × Fin L),
    HasLaw (fun ω => (EuclideanSpace.equiv (Fin N) ℝ).symm (w i.1 i.2 ω))
      (multivariateGaussian 0 SigW) μ
  /-- The `w_{t,l}` are independent over frames and trials. -/
  noise_indep : iIndepFun
    (fun i : Fin T × Fin L =>
      fun ω => (EuclideanSpace.equiv (Fin N) ℝ).symm (w i.1 i.2 ω)) μ
  /-- `x_{t,l} ~ N(μx, Σx)` for each frame and trial. -/
  latent_law : ∀ (t : Fin T) (l : Fin L),
    HasLaw (fun ω => (EuclideanSpace.equiv (Fin N) ℝ).symm (x t l ω))
      (multivariateGaussian μx SigX) μ
  /-- Repeated trials are independent: the per-trial bundles of latent covariates, noise,
  spikes, fluorescence and calcium are independent across `l : Fin L` (the source's
  independence of repeated trials). Frames within a trial are bundled together, so no
  independence across frames is asserted here. -/
  trial_indep : iIndepFun (fun l : Fin L => fun ω : Ω =>
    (fun t => x t l ω, fun t => w t l ω, fun t => n t l ω,
      fun t => y t l ω, fun t => z t l ω)) μ

/-- **Signal and noise correlation matrices** of the two-photon state-space model
(Rupasinghe et al. 2021, Methods). For a forward model `F` with `T ≥ 1` frames (`hT`),
fixed stimulus sequence `F.s`, kernel matrix `F.D = [d_1, …, d_N]` and latent (noise)
covariance `F.SigX` with positive diagonals (`hs` for the signal covariance
`Σs = Dᵀ cov(s, s) D`, `hx` for `Σx`), this is the pair `(S, N)` with
`S = correlationOf (signalCov F.s F.D)` and `N = correlationOf F.SigX`, i.e.
`S_ij = (Σs)_ij / √(Σs_ii Σs_jj)` and `N_ij = (Σx)_ij / √(Σx_ii Σx_jj)`.

Source: A. Rupasinghe, N. Francis, J. Liu, Z. Bowen, P. O. Kanold, B. Babadi, "Direct
extraction of signal and noise correlations from two-photon calcium imaging of ensemble
neuronal activity", eLife 10 (2021) e68046, Methods ("Proposed forward model"). -/
public def_wanted signalNoiseCorrelations (N T L M : ℕ) (Ω : Type*) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : TwoPhotonForwardModel N T L M Ω μ)
    (hT : 0 < T)
    (hs : ∀ (i : Fin N), 0 < signalCov F.s F.D i i)
    (hx : ∀ (i : Fin N), 0 < F.SigX i i) :
    { p : Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ //
      p = (correlationOf (signalCov F.s F.D), correlationOf F.SigX) }

end WantedExt.Biology.Neuroscience.TwoPhotonCorrelationsWanted
