/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Physics.ComptonGaugeCancellation
import Physlib.Relativity.Fermions.Dirac.GammaMatrices

/-!
# Tests for gauge cancellation in the lowest-order Compton amplitude

The chiral-representation gamma matrices satisfy the Clifford relation. For mass `1`,
incoming momentum `(1, 0, 0, 0)`, photon momenta `(1, 1, 0, 0)` and `(-3/4, -1/4, 0, 0)`
and outgoing momentum `(5/4, 3/4, 0, 0)`, momentum is conserved and the Minkowski
squares `(p₁ + q₁)² = 3` and `(p₁ + q₂)² = 0` stay off the `m² = 1` pole. Both orderings
of the Compton matrix then vanish on the polarization with components `1`, `I`,
`1 + I` and `2`, for any spinors satisfying the Dirac equations. The Dirac equations
are hypotheses here: `WantedExt.Physics.comptonSlash` is not exposed, so its values
cannot be computed from this module.

Source: R. P. Feynman, *Space-Time Approach to Quantum Electrodynamics*, Physical Review
76 (1949), 769–789, §4, Eq. (15), p. 776, and §8, pp. 780–781, including Eq. (34),
https://doi.org/10.1103/PhysRev.76.769;
published scan: https://authors.library.caltech.edu/records/ppc9p-p4r89.
J. C. Ward, *An Identity in Quantum Electrodynamics*, Physical Review 78 (1950), 182,
https://doi.org/10.1103/PhysRev.78.182.
-/

namespace MathlibExtTest.Physics.ComptonGaugeCancellation

open Matrix

private noncomputable def testGamma (μ : Fin 1 ⊕ Fin 3) : Matrix (Fin 4) (Fin 4) ℂ :=
  LinearMap.toMatrix Fermion.Dirac.chiralBasis Fermion.Dirac.chiralBasis
    (Fermion.Dirac.gamma μ)

private theorem testClifford : ∀ μ ν, testGamma μ * testGamma ν +
    testGamma ν * testGamma μ =
    (2 * (minkowskiMatrix μ ν : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  intro μ ν
  simp only [testGamma]
  rw [← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul, ← map_add,
    Fermion.Dirac.gamma_anticomm, map_smul, LinearMap.toMatrix_one]

private def p₁ : (Fin 1 ⊕ Fin 3) → ℝ := Sum.elim ![1] ![0, 0, 0]

private def q₁ : (Fin 1 ⊕ Fin 3) → ℝ := Sum.elim ![1] ![1, 0, 0]

private noncomputable def q₂ : (Fin 1 ⊕ Fin 3) → ℝ := Sum.elim ![-3 / 4] ![-1 / 4, 0, 0]

private noncomputable def p₂ : (Fin 1 ⊕ Fin 3) → ℝ := Sum.elim ![5 / 4] ![3 / 4, 0, 0]

private def e₀ : (Fin 1 ⊕ Fin 3) → ℂ :=
  Sum.elim ![1] ![Complex.I, 1 + Complex.I, 2]

private theorem testMomentum : p₁ + q₁ + q₂ = p₂ := by
  ext μ
  fin_cases μ <;> norm_num [p₁, q₁, q₂, p₂, Pi.add_apply]

private theorem testOffPole₁ :
    dotProduct (p₁ + q₁) (minkowskiMatrix *ᵥ (p₁ + q₁)) ≠ (1 : ℝ) ^ 2 := by
  simp only [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three,
    Pi.add_apply, p₁, q₁, minkowskiMatrix.mulVec_inl_0, minkowskiMatrix.mulVec_inr_i]
  norm_num

private theorem testOffPole₂ :
    dotProduct (p₁ + q₂) (minkowskiMatrix *ᵥ (p₁ + q₂)) ≠ (1 : ℝ) ^ 2 := by
  simp only [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three,
    Pi.add_apply, p₁, q₂, minkowskiMatrix.mulVec_inl_0, minkowskiMatrix.mulVec_inr_i]
  norm_num

private noncomputable def testM (e₁ e₂ : (Fin 1 ⊕ Fin 3) → ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  let D₁ := WantedExt.Physics.comptonSlash testGamma (fun μ => ((p₁ μ : ℝ) : ℂ)) +
    WantedExt.Physics.comptonSlash testGamma (fun μ => ((q₁ μ : ℝ) : ℂ)) -
    (((1 : ℝ)) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)
  let D₂ := WantedExt.Physics.comptonSlash testGamma (fun μ => ((p₁ μ : ℝ) : ℂ)) +
    WantedExt.Physics.comptonSlash testGamma (fun μ => ((q₂ μ : ℝ) : ℂ)) -
    (((1 : ℝ)) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)
  WantedExt.Physics.comptonSlash testGamma e₂ * D₁⁻¹ *
      WantedExt.Physics.comptonSlash testGamma e₁ +
    WantedExt.Physics.comptonSlash testGamma e₁ * D₂⁻¹ *
      WantedExt.Physics.comptonSlash testGamma e₂

example (u₁ u₂ : Fin 4 → ℂ)
    (hDiracIn : WantedExt.Physics.comptonSlash testGamma (fun μ => ((p₁ μ : ℝ) : ℂ))
      *ᵥ u₁ = (((1 : ℝ)) : ℂ) • u₁)
    (hDiracOut : (star u₂ ᵥ* testGamma (Sum.inl 0)) ᵥ*
        WantedExt.Physics.comptonSlash testGamma (fun μ => ((p₂ μ : ℝ) : ℂ))
      = (((1 : ℝ)) : ℂ) • (star u₂ ᵥ* testGamma (Sum.inl 0))) :
    dotProduct (star u₂ ᵥ* testGamma (Sum.inl 0))
      (testM e₀ (fun μ => ((q₂ μ : ℝ) : ℂ)) *ᵥ u₁) = 0 :=
  (WantedExt.Physics.compton_gauge_cancellation testGamma testClifford 1 one_pos p₁ p₂
    q₁ q₂ testMomentum u₁ u₂ hDiracIn hDiracOut testOffPole₁ testOffPole₂ e₀).1

example (u₁ u₂ : Fin 4 → ℂ)
    (hDiracIn : WantedExt.Physics.comptonSlash testGamma (fun μ => ((p₁ μ : ℝ) : ℂ))
      *ᵥ u₁ = (((1 : ℝ)) : ℂ) • u₁)
    (hDiracOut : (star u₂ ᵥ* testGamma (Sum.inl 0)) ᵥ*
        WantedExt.Physics.comptonSlash testGamma (fun μ => ((p₂ μ : ℝ) : ℂ))
      = (((1 : ℝ)) : ℂ) • (star u₂ ᵥ* testGamma (Sum.inl 0))) :
    dotProduct (star u₂ ᵥ* testGamma (Sum.inl 0))
      (testM (fun μ => ((q₁ μ : ℝ) : ℂ)) e₀ *ᵥ u₁) = 0 :=
  (WantedExt.Physics.compton_gauge_cancellation testGamma testClifford 1 one_pos p₁ p₂
    q₁ q₂ testMomentum u₁ u₂ hDiracIn hDiracOut testOffPole₁ testOffPole₂ e₀).2

end MathlibExtTest.Physics.ComptonGaugeCancellation
