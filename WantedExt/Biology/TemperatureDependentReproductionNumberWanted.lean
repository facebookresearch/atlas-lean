/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

namespace WantedExt.Biology.TemperatureDependentReproductionNumberWanted

open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

/-- The new-infection matrix of the reduced two-type model (index `0` humans, index `1`
mosquitoes). Its diagonal is zero. Entry `(0, 1)` is `a * b * exp (-μ / PDR)`, the rate at which
one infectious mosquito infects humans, where `exp (-μ / PDR)` is the mosquito's probability of
surviving the extrinsic incubation period `1 / PDR`. Entry `(1, 0)` is `a * c * M / N`, the rate
at which one infectious human infects mosquitoes, where `M = EFD * pEA * MDR / μ ^ 2` is the
disease-free adult mosquito abundance.
See Ryan et al. (2019), DOI: https://doi.org/10.1371/journal.pntd.0007213. -/
noncomputable def infectionMatrix (a b c μ PDR EFD pEA MDR N : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, a * b * Real.exp (-μ / PDR);
    a * c * (EFD * pEA * MDR / μ ^ 2) / N, 0]

/-- Human recovery and adult mosquito mortality rates in the reduced two-type model. -/
def removalMatrix (r μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![r, 0; 0, μ]

/-- **Temperature-dependent reproduction number for a mosquito-borne virus.**
For the reduced Ross–Macdonald next-generation model specified by `infectionMatrix` and
`removalMatrix`, the existing matrix `R0` equals the displayed square-root formula.
Here `a` is biting rate, `b * c` is vector competence, `μ` is adult mosquito mortality,
`PDR` is pathogen development rate, `EFD` is eggs per female per day, `pEA` is egg-to-adult
survival probability, and `MDR` is egg-to-adult development rate. Human population `N`
and recovery rate `r` are positive and independent of temperature.

Nonnegative traits may vanish; denominators `μ` and `PDR` are strictly positive on `D`.
The temperature-only curve `q` determines `R0` up to the positive constant
`k = 1 / sqrt (N * r)`. The reported normalization `q / M` is conditional on an attained
positive maximum `M` on the chosen temperature domain `D`; temperature dependence alone
does not ensure such a maximum. This normalized curve lies in `[0,1]`, attains `1`, and
preserves positivity. Positivity means all transmission-enabling traits are positive:
temperature does not by itself preclude transmission; it does not assert an epidemic.

Sources: Ryan SJ, Carlson CJ, Mordecai EA, Johnson LR, "Global expansion and redistribution
of Aedes-borne virus transmission risk with climate change", PLOS Neglected Tropical Diseases
13:e0007213 (2019), "The temperature dependent R0 model",
https://doi.org/10.1371/journal.pntd.0007213; Mordecai EA, Cohen JM, Evans MV, et al.,
"Detecting the impact of temperature on transmission of Zika, dengue, and chikungunya using
mechanistic models", PLOS Neglected Tropical Diseases 11:e0005568 (2017),
https://doi.org/10.1371/journal.pntd.0005568. -/
theorem_wanted R0_temperature_formula (D : Set ℝ)
    (a b c μ PDR EFD pEA MDR : ℝ → ℝ) (N r : ℝ)
    (hN : 0 < N) (hr : 0 < r)
    (ha : ∀ T ∈ D, 0 ≤ a T) (hb : ∀ T ∈ D, 0 ≤ b T)
    (hc : ∀ T ∈ D, 0 ≤ c T) (hμ : ∀ T ∈ D, 0 < μ T)
    (hPDR : ∀ T ∈ D, 0 < PDR T) (hEFD : ∀ T ∈ D, 0 ≤ EFD T)
    (hpEA : ∀ T ∈ D, pEA T ∈ Set.Icc (0 : ℝ) 1)
    (hMDR : ∀ T ∈ D, 0 ≤ MDR T) :
    let R := fun T => R0 (infectionMatrix (a T) (b T) (c T) (μ T) (PDR T)
      (EFD T) (pEA T) (MDR T) N) (removalMatrix r (μ T))
    let q := fun T => Real.sqrt
      (a T ^ 2 * b T * c T * Real.exp (-μ T / PDR T) * EFD T * pEA T * MDR T /
        μ T ^ 3)
    let k := 1 / Real.sqrt (N * r)
    (∀ T ∈ D, R T = Real.sqrt
      (a T ^ 2 * b T * c T * Real.exp (-μ T / PDR T) * EFD T * pEA T * MDR T /
        (N * r * μ T ^ 3))) ∧
    (0 < k ∧ ∀ T ∈ D, R T = k * q T) ∧
    (∀ (M : ℝ), IsGreatest (q '' D) M → 0 < M →
      (∀ T ∈ D, R T / (k * M) = q T / M ∧
        q T / M ∈ Set.Icc (0 : ℝ) 1 ∧ (0 < q T / M ↔ 0 < R T)) ∧
      ∃ T ∈ D, q T / M = 1) ∧
    (∀ T ∈ D, 0 < R T ↔
      0 < a T ∧ 0 < b T ∧ 0 < c T ∧ 0 < EFD T ∧ 0 < pEA T ∧ 0 < MDR T)

end WantedExt.Biology.TemperatureDependentReproductionNumberWanted
