/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

namespace MathlibExt.Geometry.FiniteClassicalCoulombJelliumEnergyWanted

open MeasureTheory

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- **Finite classical Coulomb jellium energy.** Let $N$ be a positive integer, let
$\Omega \subset \mathbb{R}^3$ be a bounded measurable region of volume $N$, and let
$x_1, \ldots, x_N$ be distinct points of $\mathbb{R}^3$. With unit point charges, a
background of density $-1$ on $\Omega$, and no kinetic energy, the jellium energy is
$E_{\mathrm{Jel}}(\Omega; x_1, \ldots, x_N) = \sum_{1 \le i < j \le N} |x_i - x_j|^{-1}
- \sum_{i=1}^N \int_\Omega |x_i - y|^{-1} \, dy
+ \frac12 \int_\Omega \int_\Omega |y - z|^{-1} \, dy \, dz$,
where $|\cdot|$ is the Euclidean norm and all integrals are with respect to Lebesgue
measure. The first sum excludes point self-interactions; the other terms are the
interaction of the points with the background and the self-energy of the background.

Sources: Mathieu Lewin, Elliott H. Lieb and Robert Seiringer, *Floating Wigner crystal
with no boundary charge fluctuations*, Phys. Rev. B **100** (2019), 035127, §II,
equation (1), https://doi.org/10.1103/PhysRevB.100.035127; Xavier Blanc and Mathieu
Lewin, *The crystallization conjecture: a review*, EMS Surv. Math. Sci. **2** (2015),
255–306, §2.6, equation (36), https://doi.org/10.4171/EMSS/13. -/
public def_wanted jelliumEnergy (N : ℕ) (hN : 0 < N)
    (Ω : Set ℝ³) (hΩmeas : MeasurableSet Ω)
    (hΩbdd : Bornology.IsBounded Ω) (hΩvol : (volume Ω).toReal = N)
    (x : Fin N → ℝ³) (hx : Function.Injective x) :
    { E : ℝ //
      E = ((∑ i : Fin N, ∑ j : Fin N, if i < j then ‖x i - x j‖⁻¹ else 0)
        - (∑ i : Fin N, ∫ y in Ω, ‖x i - y‖⁻¹))
        + (1 / 2) * (∫ y in Ω, (∫ z in Ω, ‖y - z‖⁻¹)) }

-- Sanity check: the three summands are top-level terms, i.e. the energy has the
-- form `(A - B) + C`. This fails if the integral notation swallows the trailing `+`.
example (N : ℕ) (Ω : Set ℝ³) (x : Fin N → ℝ³) (A B C : ℝ)
    (hA : A = ∑ i : Fin N, ∑ j : Fin N, if i < j then ‖x i - x j‖⁻¹ else 0)
    (hB : B = ∑ i : Fin N, ∫ y in Ω, ‖x i - y‖⁻¹)
    (hC : C = ∫ y in Ω, (∫ z in Ω, ‖y - z‖⁻¹)) :
    (((∑ i : Fin N, ∑ j : Fin N, if i < j then ‖x i - x j‖⁻¹ else 0)
      - (∑ i : Fin N, ∫ y in Ω, ‖x i - y‖⁻¹))
      + (1 / 2) * (∫ y in Ω, (∫ z in Ω, ‖y - z‖⁻¹)))
    = A - B + 1 / 2 * C := by rw [hA, hB, hC]

end MathlibExt.Geometry.FiniteClassicalCoulombJelliumEnergyWanted
