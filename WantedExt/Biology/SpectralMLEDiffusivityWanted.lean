/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PatternFormation.SpectralMLEDiffusivity
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.Adapted

/-!
# High-frequency asymptotics for spectral diffusivity estimation

Use real Fourier coordinates on a periodic box. Opposite lattice frequencies label the two real
sine/cosine directions, with multiplicity; the zero mode is absent. Time `T` remains fixed.
The energy uses only the first `N` mode histories. The plug-in quotient also takes the fitted
reaction. Measurability on the full probability space does not imply observability from those
`N` histories: the fit or the retained coordinates of `F(fit, X)` can depend on higher modes.
Causality restricts time, not spatial modes. For a statistic of the observed projection alone,
the fitted reaction pairing must also be recoverable from that projection. The two estimator
targets allow arbitrary tight measurable plug-in fits, not only the solutions of the joint
score equations in Theorem 5. No low-contrast polynomial error rate is asserted here.
-/

@[expose] public section

namespace SpectralDiffusivity

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

noncomputable section

/-- For positive spectral eigenvalues `lam`, a modal history `y k t`, real order `s` and horizon
`T ≥ 0`, the extended Sobolev size is `sup_{0≤t≤T} (∑ₖ λₖˢ |yₖ(t)|²)^(1/2)`.
The nonnegative extended sum is infinite, not zero, outside the Sobolev space.
Sources: Pasemann et al., arXiv:2005.09421, §2.1, the definition of `Hˢ` and (6). -/
def sobolevSize (lam : ℕ → ℝ) (s T : ℝ) (y : ℕ → ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ t : Set.Icc (0 : ℝ) T,
    (∑' k, ENNReal.ofReal (lam k ^ s * y k t ^ 2)) ^ (1 / 2 : ℝ)

/-- A modal path `y` belongs to `C([0,T]; Hˢ)` if its coordinates weighted by `λₖ^(s/2)`
on `[0,T]` are those of a continuous `ℓ²`-valued path. For the Sobolev interpretation the
spectrum is positive and the horizon nonnegative.
Sources: Pasemann et al., arXiv:2005.09421, §2.1.2, domain of condition `(Fₛ,η)`. -/
def continuousSobolev (lam : ℕ → ℝ) (s T : ℝ) (y : ℕ → ℝ → ℝ) : Prop :=
  ∃ z : C(Set.Icc (0 : ℝ) T, lp (fun _ : ℕ ↦ ℝ) 2),
    ∀ t k, z t k = lam k ^ (s / 2) * y k t

/-- A spectral experiment on a probability space, in dimension `d > 0`, with `K` nuisance
parameters: a positive box spectrum in nondecreasing order, counted with multiplicity and obeying
Weyl's law with `Λ > 0`; `θ, σ, T > 0`, `γ > d/4`; and a nonempty Sobolev range from `s₀ > 0`
to `2γ+1−d/2` with gain `η > 0`. The reaction depends only on the history up to the current
time. The adapted coordinates solve (5) under independent standard
Brownian modes with future increments independent of the past. Their initial Sobolev norms of
every nonnegative order have all moments, and the continuous solution has all supremum-norm
moments at order zero and throughout the range. At each order there are `b, ε > 0` and a
continuous nonnegative nuisance-dependent coefficient bounding the output norm at `s−2+η+ε` by
`c(q)(1+‖y‖)ᵇ` for every continuous Sobolev history. These are model assumptions: they mention
neither the contrast parameter nor a nuisance fit.
Sources: Pasemann et al., arXiv:2005.09421, §§2.1–2.2, (5), (6), `(Fₛ,η)`, and Lemma 4. -/
def regularSpectralModel {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    (d K : ℕ) (θ σ γ η s₀ T Λ : ℝ) (lam : ℕ → ℝ) (x : Ω → ℕ → ℝ → ℝ)
    (F : (Fin K → ℝ) → (ℕ → ℝ → ℝ) → ℕ → ℝ → ℝ) (q : Fin K → ℝ) : Prop :=
  0 < d ∧ 0 < θ ∧ 0 < σ ∧ 0 < T ∧ 0 < Λ ∧ (d : ℝ) / 4 < γ ∧ 0 < η ∧
  0 < s₀ ∧ s₀ < 2 * γ + 1 - (d : ℝ) / 2 ∧ (∀ k, 0 < lam k) ∧ Monotone lam ∧
  (∃ L : Fin d → ℝ, (∀ i, 0 < L i) ∧
    ∃ freq : ℕ ≃ {v : Fin d → ℤ // v ≠ 0},
      ∀ k, lam k = ∑ i, (2 * Real.pi * ((freq k).val i : ℝ) / L i) ^ 2) ∧
  Tendsto (fun k : ℕ ↦ lam k / (k : ℝ) ^ (2 / (d : ℝ))) atTop (𝓝 Λ) ∧
  (∀ a t, t ∈ Set.Icc (0 : ℝ) T → ∀ y z : ℕ → ℝ → ℝ,
    (∀ k u, u ∈ Set.Icc (0 : ℝ) t → y k u = z k u) → ∀ k, F a y k t = F a z k t) ∧
  (∃ (fil : Filtration ℝ≥0 m) (W : ℕ → ℝ≥0 → Ω → ℝ),
    (∀ k, IsBrownianReal (W k) P ∧ Adapted fil (W k) ∧
      Adapted fil (fun t ω ↦ x ω k t)) ∧
    iIndepFun (fun k ω (t : ℝ≥0) ↦ W k t ω) P ∧
    (∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω k ↦ W k t ω - W k s ω) inferInstance) (fil s) P) ∧
    ∀ᵐ ω ∂P, continuousSobolev lam 0 T (x ω) ∧ ∀ k,
      IntervalIntegrable (fun u ↦ F q (x ω) k u) volume 0 T ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, x ω k t = x ω k 0 +
        (∫ u in 0..t, -θ * lam k * x ω k u + F q (x ω) k u) +
        σ * lam k ^ (-γ) * W k t.toNNReal ω) ∧
  (∀ s : ℝ, 0 ≤ s → ∀ p : ℝ, 1 ≤ p →
    (∫⁻ ω, sobolevSize lam s 0 (x ω) ^ p ∂P) < ⊤) ∧
  (∀ s : ℝ, (s = 0 ∨ (s₀ ≤ s ∧ s < 2 * γ + 1 - (d : ℝ) / 2)) →
    (∀ᵐ ω ∂P, continuousSobolev lam s T (x ω)) ∧
    ∀ p : ℝ, 1 ≤ p → (∫⁻ ω, sobolevSize lam s T (x ω) ^ p ∂P) < ⊤) ∧
  (∀ s : ℝ, s₀ ≤ s → s < 2 * γ + 1 - (d : ℝ) / 2 →
    ∃ b ε : ℝ, 0 < b ∧ 0 < ε ∧ ∃ c : (Fin K → ℝ) → ℝ, Continuous c ∧
      ∀ a y, continuousSobolev lam s T y → 0 ≤ c a ∧
        continuousSobolev lam (s - 2 + η + ε) T (F a y) ∧
        sobolevSize lam (s - 2 + η + ε) T (F a y) ≤
          ENNReal.ofReal (c a) * (1 + sobolevSize lam s T y) ^ b)

/-- For the modal data `x`, reaction `F`, spectrum `lam`, noise `σ λₖ^(-γ)`, contrast `α` and
horizon `T`, a plug-in nuisance fit is admissible here if it is measurable up to null sets at
each cutoff and bounded in probability uniformly over all large cutoffs, the resulting quotient
is measurable up to null sets, and at every sufficiently large cutoff its energy is nonzero
almost surely. Measurability is with respect to the full sample space, not the sigma-algebra of
the retained paths. No joint score equation is imposed on the supplied fit.
Sources: Pasemann et al., arXiv:2005.09421, §2.2, (21)–(22) and Theorem 5. The source uses a
joint-score solution; this plug-in condition retains its tightness, not joint-score solvability. -/
def admissiblePluginFit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {K : ℕ}
    (σ γ α T : ℝ) (lam : ℕ → ℝ) (x : Ω → ℕ → ℝ → ℝ)
    (F : (Fin K → ℝ) → (ℕ → ℝ → ℝ) → ℕ → ℝ → ℝ) (fit : ℕ → Ω → Fin K → ℝ) : Prop :=
  (∀ N, AEMeasurable (fit N) P) ∧
  (∃ N₀ : ℕ, ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, ∀ N ≥ N₀, P {ω | R < ‖fit N ω‖} ≤ ε) ∧
  (∀ N, AEMeasurable (fun ω ↦ estimate lam (fun k ↦ σ * lam k ^ (-γ)) α T N (x ω)
    (F (fit N ω) (x ω))) P) ∧ ∀ᶠ N in atTop, ∀ᵐ ω ∂P, energy lam α T N (x ω) ≠ 0

/-- Under `regularSpectralModel` (positive dimension, diffusivity, horizon, noise intensity and
Weyl constant; `γ > d/4`; a positive ordered box spectrum; an adapted solution of the causal
modal equation with independent Brownian noise, smooth initial data, the specified Sobolev
moments and positive reaction smoothing), suppose `α > γ−d/4−1/2`. Put `a = 2α−2γ+1`. The
energy of the first `N` modes divided by `σ² N^(1+2a/d)` tends in probability to
`T Λᵃ d/(2θ(2a+d))`. There is no fitted nuisance vector or score-solvability assumption.
Sources: Pasemann et al., arXiv:2005.09421, Lemma 4, (23)–(25), with the intensity in (5)
normalized out (the zero-start linear reference solution is proportional to `σ`). -/
theorem_wanted energy_growth_in_probability {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (d K : ℕ) (θ σ γ α η s₀ T Λ : ℝ)
    (lam : ℕ → ℝ) (x : Ω → ℕ → ℝ → ℝ)
    (F : (Fin K → ℝ) → (ℕ → ℝ → ℝ) → ℕ → ℝ → ℝ) (q : Fin K → ℝ)
    (h : regularSpectralModel P d K θ σ γ η s₀ T Λ lam x F q)
    (hα : γ - (d : ℝ) / 4 - 1 / 2 < α) :
    let a := 2 * α - 2 * γ + 1
    TendstoInMeasure P (fun N ω ↦ energy lam α T N (x ω) / (σ ^ 2 * (N : ℝ) ^ (1 + 2 * a / d)))
      atTop (fun _ ↦ T * Λ ^ a * d / (2 * θ * (2 * a + d)))

/-- Plug-in consistency target. For `regularSpectralModel` (positive dimension, horizon,
noise amplitude and diffusivity, `γ > d/4`, Weyl spectrum, adapted solution with smooth initial
data and the specified moment and positive reaction-gain bounds), assume `α > γ−d/4−1/2`.
If `admissiblePluginFit` holds (measurable, tight fits, measurable quotient, and eventually
nonzero energy almost surely), the fixed-horizon quotient tends in probability to `θ`. Neither
the fit nor the reaction pairing is required to be a function of the first `N` paths alone.
Sources: Pasemann et al., arXiv:2005.09421, (21)–(22), Theorem 5(1). The source treats a
joint-score solution; it does not state this generalization to an arbitrary admissible fit. -/
theorem_wanted estimate_consistent {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (d K : ℕ) (θ σ γ α η s₀ T Λ : ℝ)
    (lam : ℕ → ℝ) (x : Ω → ℕ → ℝ → ℝ)
    (F : (Fin K → ℝ) → (ℕ → ℝ → ℝ) → ℕ → ℝ → ℝ) (q : Fin K → ℝ)
    (fit : ℕ → Ω → Fin K → ℝ) (h : regularSpectralModel P d K θ σ γ η s₀ T Λ lam x F q)
    (hfit : admissiblePluginFit P σ γ α T lam x F fit)
    (hα : γ - (d : ℝ) / 4 - 1 / 2 < α) :
    TendstoInMeasure P (fun N ω ↦ estimate lam (fun k ↦ σ * lam k ^ (-γ)) α T N (x ω)
      (F (fit N ω) (x ω))) atTop (fun _ ↦ θ)

/-- Plug-in Gaussian limit target. Under `regularSpectralModel` (positive dimension, horizon,
Weyl constant, diffusivity and noise intensity; `γ > d/4`, independent Brownian modes, adapted
solution with smooth initial data, Sobolev moments and reaction smoothing), assume `η > 1+d/2`
and `α > γ−d/8−1/4`. For an `admissiblePluginFit` (measurable and tight, with measurable
quotient and eventually almost surely nonzero energy), the centered estimate times `N^(1/2+1/d)`
tends in distribution to a centered Gaussian of variance `2θ(4α−4γ+d+2)²/(TdΛ(8α−8γ+d+2))`.
This target does not require the fitted reaction pairing to be observable from the cutoff alone.
The contrast threshold applies Lemma 4 also at `2α−γ`; the single power of `Λ` comes from the
ratio `C_(2α−γ)/C_α²` in the proof, not the printed exponent in (26).
Sources: Pasemann et al., arXiv:2005.09421, Lemma 4 and Theorem 5(3), proof following (27).
The source treats a joint-score solution; it does not state this arbitrary plug-in version. -/
theorem_wanted estimate_asymptotically_normal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (d K : ℕ) (θ σ γ α η s₀ T Λ : ℝ)
    (lam : ℕ → ℝ) (x : Ω → ℕ → ℝ → ℝ)
    (F : (Fin K → ℝ) → (ℕ → ℝ → ℝ) → ℕ → ℝ → ℝ) (q : Fin K → ℝ)
    (fit : ℕ → Ω → Fin K → ℝ) (h : regularSpectralModel P d K θ σ γ η s₀ T Λ lam x F q)
    (hfit : admissiblePluginFit P σ γ α T lam x F fit)
    (hη : 1 + (d : ℝ) / 2 < η) (hα : γ - (d : ℝ) / 8 - 1 / 4 < α) :
    TendstoInDistribution (fun (N : ℕ) ω ↦ (N : ℝ) ^ (1 / 2 + 1 / (d : ℝ)) *
      (estimate lam (fun k ↦ σ * lam k ^ (-γ)) α T N (x ω) (F (fit N ω) (x ω)) - θ))
      atTop id (fun _ ↦ P) (gaussianReal 0
        (2 * θ * (4 * α - 4 * γ + d + 2) ^ 2 / (T * d * Λ * (8 * α - 8 * γ + d + 2))).toNNReal)

end

end SpectralDiffusivity
