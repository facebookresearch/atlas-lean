/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support

@[expose] public section

namespace WantedExt.Biology.SegregatedTravellingWaveWanted

open MeasureTheory Filter Topology Set

/-- The occupied open band of phenotype `i + 1`; phenotype one extends to minus infinity.
There are `k + 2` phenotypes, indexed from zero in Lean. -/
def waveBand (k : ℕ) (z : Fin (k + 2) → ℝ) (i : Fin (k + 2)) : Set ℝ :=
  if i = 0 then Iio (z i) else Ioo (z (i - 1)) (z i)

/-- A segregated travelling wave for the weighted-pressure model. The densities are zero
at interfaces; their weighted sum agrees almost everywhere with the continuous pressure
representative. Pressure is twice continuously differentiable inside bands and may have kinks
at their endpoints.
The weak equation is `-c nᵢ' - μᵢ (nᵢ p')' = αᵢ G(p) nᵢ`, including transmission across
interfaces, tested against continuously differentiable functions of compact support. -/
structure IsSegregatedTravellingWave (k : ℕ) (ω μ α M : Fin (k + 2) → ℝ)
    (G : ℝ → ℝ) (pbar c : ℝ) (z : Fin (k + 2) → ℝ)
    (n : Fin (k + 2) → ℝ → ℝ) (p : ℝ → ℝ) : Prop where
  speed_pos : 0 < c
  interface_zero : z 0 = 0
  interfaces_ordered : StrictMono z
  density_nonneg : ∀ i x, 0 ≤ n i x
  density_pos : ∀ i x, x ∈ waveBand k z i → 0 < n i x
  density_zero : ∀ i x, x ∉ waveBand k z i → n i x = 0
  density_continuous : ∀ i, ContinuousOn (n i) (waveBand k z i)
  density_decreasing : ∀ i, StrictAntiOn (n i) (waveBand k z i)
  mass_integrable : ∀ i, i ≠ 0 → IntegrableOn (n i) (waveBand k z i)
  mass_eq : ∀ i, i ≠ 0 → ∫ x in waveBand k z i, n i x = M i
  pressure_eq : ∀ᵐ x ∂volume, p x = ∑ i, ω i * n i x
  pressure_rear : Tendsto p atBot (𝓝 pbar)
  pressure_continuous : Continuous p
  pressure_pos : ∀ x, x < z (Fin.last (k + 1)) → 0 < p x
  pressure_decreasing : StrictAntiOn p (Iio (z (Fin.last (k + 1))))
  pressure_zero : ∀ x, z (Fin.last (k + 1)) ≤ x → p x = 0
  pressure_smooth : ∀ i, ContDiffOn ℝ 2 p (waveBand k z i)
  pressure_at_zero : p 0 = Real.sqrt
    (2 * c * ∑ j ∈ Finset.univ.erase 0, ω j * M j / μ j)
  interface_slopes : ∀ i j, i.val + 1 = j.val →
    HasDerivWithinAt p (-c / μ i) (Iic (z i)) (z i) ∧
      HasDerivWithinAt p (-c / μ j) (Ici (z i)) (z i)
  wave_equation : ∀ (i : Fin (k + 2)) (φ : ℝ → ℝ),
    ContDiff ℝ 1 φ → HasCompactSupport φ →
      Integrable (fun x => (c * n i x + μ i * n i x * deriv p x) * deriv φ x) ∧
      Integrable (fun x => α i * G (p x) * n i x * φ x) ∧
      (∫ x, (c * n i x + μ i * n i x * deriv p x) * deriv φ x) =
        ∫ x, α i * G (p x) * n i x * φ x

/-- **Segregated travelling waves of a multi-phenotype pressure model**
(Carrillo–Lorenzi–Macfarlane, Theorem 1). For positive pressure weights, strictly increasing
positive mobilities, and proliferation only in phenotype one, every choice of positive
masses for the remaining phenotypes admits a positive-speed travelling wave. Phenotype one
occupies the rear, and phenotypes of increasing mobility occupy successive decreasing bands.
The pressure tends to the homeostatic value at minus infinity, is continuous and decreasing
up to the invading edge, has the stated square-root value at zero, and satisfies both
one-sided slope conditions at every internal interface.

The growth law has negative derivative on nonnegative pressures and vanishes at the positive
homeostatic pressure; `G : ℝ → ℝ` already makes `G 0` finite. There are `k + 2 ≥ 2` phenotypes;
Lean index `i` represents source phenotype `i + 1`. The profiles are classical inside their
bands and solve the travelling-wave equation weakly on the whole line. The open-band support
convention is interpreted using a continuous representative of the almost-everywhere weighted
pressure: assigning zero density at an interface does not assign zero to that representative.

Source: J. A. Carrillo, T. Lorenzi and F. R. Macfarlane,
"Spatial segregation across travelling fronts in individual-based and continuum models for
the growth of heterogeneous cell populations", Bulletin of Mathematical Biology 87 (2025),
77, equations (6)–(9), (13)–(20), Remark 2 and Theorem 1.
https://doi.org/10.1007/s11538-025-01452-y -/
public theorem_wanted exists_segregatedTravellingWave (k : ℕ)
    (ω μ α : Fin (k + 2) → ℝ) (G : ℝ → ℝ) (pbar : ℝ)
    (hω : ∀ i, 0 < ω i) (hμ : ∀ i, 0 < μ i) (hμ_order : StrictMono μ)
    (hpbar : 0 < pbar) (hG_home : G pbar = 0)
    (hG_deriv : ∀ q ∈ Ici (0 : ℝ),
      ∃ d : ℝ, HasDerivWithinAt G d (Ici 0) q ∧ d < 0)
    (hα_first : 0 < α 0) (hα_rest : ∀ i, i ≠ 0 → α i = 0)
    (M : Fin (k + 2) → ℝ) (hM : ∀ i, i ≠ 0 → 0 < M i) :
    ∃ (c : ℝ) (z : Fin (k + 2) → ℝ) (n : Fin (k + 2) → ℝ → ℝ) (p : ℝ → ℝ),
      IsSegregatedTravellingWave k ω μ α M G pbar c z n p

end WantedExt.Biology.SegregatedTravellingWaveWanted
