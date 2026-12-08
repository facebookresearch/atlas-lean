/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Complex.BigOperators
public import WantedExt.Biology.Ecology.MoranEffectWanted

@[expose] public section

namespace WantedExt.Biology.WaveletMoranWanted

open scoped BigOperators

/-- Spatial wavelet mean field at one fixed timescale. -/
noncomputable def meanField {N T : ℕ} (w : Fin N → Fin T → ℂ) (t : Fin T) : ℂ :=
  (N : ℂ)⁻¹ * ∑ n, w n t

/-- Time-averaged squared magnitude of the spatial mean field. -/
noncomputable def synchrony {N T : ℕ} (w : Fin N → Fin T → ℂ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t, Complex.normSq (meanField w t)

/-- Time-averaged complex cross moment, linear in the first argument. -/
noncomputable def timeCross {T : ℕ} (u v : Fin T → ℂ) : ℂ :=
  (T : ℂ)⁻¹ * ∑ t, u t * star (v t)

/-- Power averaged over locations and times; normalized transforms have power one. -/
noncomputable def power {N T : ℕ} (w : Fin N → Fin T → ℂ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n, (T : ℝ)⁻¹ * ∑ t, Complex.normSq (w n t)

/-- The spatial coherence of `u` and `v`: the location average $\frac1N\sum_n$ of the time cross
moments `timeCross (u n) (v n)`, divided by $\sqrt{\mathrm{power}\,u \cdot \mathrm{power}\,v}$;
it is $0$ when either power is $0$. -/
noncomputable def spatialCoherence {N T : ℕ} (u v : Fin N → Fin T → ℂ) : ℂ :=
  ((N : ℂ)⁻¹ * ∑ n, timeCross (u n) (v n)) /
    (Real.sqrt (power u * power v) : ℂ)

/-- The driver model $c \sum_k \beta_k\, w_{k,n}(t)$: the combination of the driver transforms `w k`
with complex coefficients `β k`, times the common real factor `c`. -/
noncomputable def driverModel {N T K : ℕ} (w : Fin K → Fin N → Fin T → ℂ)
    (β : Fin K → ℂ) (c : ℝ) (n : Fin N) (t : Fin T) : ℂ :=
  (c : ℂ) * ∑ k, β k * w k n t

/-- The synchrony attributable to the drivers: the synchrony of `model` times the squared magnitude
of the spatial coherence of `response` with `model`. -/
noncomputable def attributableSynchrony {N T : ℕ} (response model : Fin N → Fin T → ℂ) : ℝ :=
  synchrony model * Complex.normSq (spatialCoherence response model)

/-- `attributableSynchrony response model` divided by `synchrony response`; it is $0$ when the
response synchrony is $0$. -/
noncomputable def explainedFraction {N T : ℕ} (response model : Fin N → Fin T → ℂ) : ℝ :=
  attributableSynchrony response model / synchrony response

/-- One ordered cross-driver contribution after shifting by the coefficient phases. -/
noncomputable def interaction {N T K : ℕ} (w : Fin K → Fin N → Fin T → ℂ)
    (β : Fin K → ℂ) (k l : Fin K) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t,
    (β k * star (β l) * meanField (w k) t * star (meanField (w l) t)).re

/-- **Wavelet Moran relation and synchrony attribution**, at an arbitrary fixed timescale,
with the interacting-driver decomposition.

This is an exact finite-array specialization: independence is represented by vanishing
complex time cross moments. In particular, `h_noise_spatial` requires distinct locations'
residuals to be orthogonal, and the other orthogonality hypotheses separate the fitted
model, additional influences, and residual noise at every pair of locations. These are
stronger sample conditions than probabilistic independence; independence alone does not
make observed finite-sample cross moments vanish. A response is decomposed into `a` times
the normalized fitted model, an additional influence `extra`, and residual noise `noise`.
With unit response and model power, coherence equals `a`, and response synchrony is
attributable synchrony plus additional synchrony plus `power noise / N`. Thus absence of
additional influences gives the source's approximation with an explicit error at most `1/N`,
and zero residual power gives exact equality. Strict excess requires positive additional
synchrony. The explained fraction is stated for positive response synchrony, with a zero
case separately.

`h_fit` maximizes squared spatial coherence over all positive, unit-power rescalings of
complex driver combinations. Coefficient moduli are effect strengths and arguments are
phase lags, expressed by their polar decomposition. A nonzero complex scalar changes the
normalized model by a unit phase and preserves both its synchrony and coherence magnitude.
The interaction sum uses ordered pairs. Pointwise aligned weighted mean fields reinforce,
while opposing ones cancel, strictly when some overlap is nonzero. For a finite surrogate
ensemble, unit phase factors with zero cross-driver phase moments remove the interactions
in the ensemble average; the common rescaling `c` is held fixed during randomization.

Source: L. W. Sheppard, E. J. Defriez, P. C. Reid and D. C. Reuman, "Synchrony is more than
its top-down and climatic parts: interacting Moran effects on phytoplankton in British
seas", PLoS Computational Biology 15 (2019), e1006744, Methods Eq. 2, Appendix S14 theorem 1,
Appendix S17 theorem 2, and Results Figs. 1 and 3,
https://doi.org/10.1371/journal.pcbi.1006744. -/
public theorem_wanted wavelet_moran
    {N T K : ℕ} (hN : 0 < N) (hT : 0 < T) (hK : 0 < K)
    (response : Fin N → Fin T → ℂ) (w : Fin K → Fin N → Fin T → ℂ)
    (β : Fin K → ℂ) (c : ℝ) (hc : 0 < c)
    (h_response_power : power response = 1)
    (h_driver_power : ∀ k, power (w k) = 1)
    (h_model_power : power (driverModel w β c) = 1)
    (h_fit : ∀ (γ : Fin K → ℂ) (d : ℝ), 0 < d → power (driverModel w γ d) = 1 →
      Complex.normSq (spatialCoherence response (driverModel w γ d)) ≤
        Complex.normSq (spatialCoherence response (driverModel w β c)))
    (a : ℂ) (extra noise : Fin N → Fin T → ℂ)
    (h_response : ∀ n t, response n t = a * driverModel w β c n t + extra n t + noise n t)
    (h_model_extra : ∀ n m, timeCross (driverModel w β c n) (extra m) = 0)
    (h_model_noise : ∀ n m, timeCross (driverModel w β c n) (noise m) = 0)
    (h_extra_noise : ∀ n m, timeCross (extra n) (noise m) = 0)
    (h_noise_spatial : ∀ n m, n ≠ m → timeCross (noise n) (noise m) = 0) :
    let model := driverModel w β c
    let coherence := spatialCoherence response model
    let A := attributableSynchrony response model
    (∀ k, β k = (‖β k‖ : ℂ) * Complex.exp ((Complex.arg (β k) : ℂ) * Complex.I))
    ∧ coherence = a
    ∧ 0 ≤ ‖coherence‖ ∧ ‖coherence‖ ≤ 1
    ∧ synchrony response = A + synchrony extra + power noise / (N : ℝ)
    ∧ 0 ≤ power noise / (N : ℝ) ∧ power noise / (N : ℝ) ≤ (N : ℝ)⁻¹
    ∧ (extra = 0 → |synchrony response - A| ≤ (N : ℝ)⁻¹)
    ∧ (extra = 0 → power noise = 0 → synchrony response = A)
    ∧ (0 < synchrony extra → A < synchrony response)
    ∧ (0 < synchrony response →
      0 ≤ explainedFraction response model ∧ explainedFraction response model ≤ 1
      ∧ explainedFraction response model =
        1 - (synchrony extra + power noise / (N : ℝ)) / synchrony response)
    ∧ (synchrony response = 0 → explainedFraction response model = 0)
    ∧ (∀ t, meanField model t = (c : ℂ) * ∑ k, β k * meanField (w k) t)
    ∧ synchrony model = c ^ 2 *
      ((∑ k, Complex.normSq (β k) * synchrony (w k)) +
        ∑ k, ∑ l ∈ Finset.univ.erase k, interaction w β k l)
    ∧ (∀ (z : ℂ), z ≠ 0 →
      let scaledModel := driverModel w (fun k => z * β k) (c / ‖z‖)
      0 < c / ‖z‖ ∧ power scaledModel = 1
      ∧ (∀ n t, scaledModel n t = (z / (‖z‖ : ℂ)) * model n t)
      ∧ synchrony scaledModel = synchrony model
      ∧ Complex.normSq (spatialCoherence response scaledModel) = Complex.normSq coherence)
    ∧ (∀ (k l : Fin K) (q : Fin T → ℝ), k ≠ l →
      (∀ t, β k * meanField (w k) t = (q t : ℂ) * (β l * meanField (w l) t)) →
      ((∀ t, 0 ≤ q t) → 0 ≤ interaction w β k l)
      ∧ ((∀ t, q t ≤ 0) → interaction w β k l ≤ 0)
      ∧ ((∀ t, 0 ≤ q t) → (∃ t, 0 < q t ∧ β l * meanField (w l) t ≠ 0) →
        0 < interaction w β k l)
      ∧ ((∀ t, q t ≤ 0) → (∃ t, q t < 0 ∧ β l * meanField (w l) t ≠ 0) →
        interaction w β k l < 0))
    ∧ (∀ (Q : ℕ), 0 < Q → ∀ (phase : Fin Q → Fin K → ℂ),
      (∀ j k, ‖phase j k‖ = 1) →
      (∀ k l, k ≠ l → (Q : ℂ)⁻¹ * ∑ j, phase j k * star (phase j l) = 0) →
      ((∀ k l, k ≠ l → (Q : ℝ)⁻¹ *
          ∑ j, interaction w (fun k => phase j k * β k) k l = 0)
        ∧ (Q : ℝ)⁻¹ * ∑ j, synchrony (driverModel w (fun k => phase j k * β k) c) =
          c ^ 2 * ∑ k, Complex.normSq (β k) * synchrony (w k)))

end WantedExt.Biology.WaveletMoranWanted
