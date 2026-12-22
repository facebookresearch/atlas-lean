/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Ambartsumian–Chandrasekhar H-function -/

namespace WantedExt.Physics.RadiativeTransfer

/-- **Ambartsumian–Chandrasekhar H-function.** Consider a semi-infinite homogeneous atmosphere
with isotropic scattering, single-scattering albedo `0 < ϖ₀ ≤ 1` and characteristic function
`Ψ = ϖ₀/2`. The diffuse reflection function `𝒮(μ, μ₀)` (with `I(0, μ) = F 𝒮(μ, μ₀)/(4μ)`) is
governed by Ambartsumian's principle of invariance, which for isotropic scattering reads
`(1/μ + 1/μ₀) 𝒮(μ, μ₀) = ϖ₀ [1 + ½∫₀¹ 𝒮(μ, μ'') dμ''/μ''] [1 + ½∫₀¹ 𝒮(μ', μ₀) dμ'/μ']`.

* There is a continuous `H` on `[0, 1]` solving `H(μ) = 1 + μH(μ)∫₀¹ Ψ H(μ')/(μ + μ') dμ'` with
  `∫₀¹ Ψ H = 1 - √(1 - ϖ₀)`, and it is the unique continuous solution with this property.
* The function `𝒮(μ, μ₀) = ϖ₀ H(μ) H(μ₀) / (1/μ + 1/μ₀)` solves the invariance equation, and
  `H(μ) = 1 + ½∫₀¹ 𝒮(μ, μ') dμ'/μ'`; equivalently
  `(1/μ + 1/μ₀) 𝒮(μ, μ₀) = ϖ₀ H(μ) H(μ₀)`.
* In the conservative case `ϖ₀ = 1`: `∫₀¹ H = 2` and `∫₀¹ μH = 2/√3`.

Sources: V. A. Ambartsumian, "Diffuse reflection of light by a foggy medium", Comptes Rendus
(Doklady) de l'Académie des Sciences de l'URSS 38 (1943), 229–232; S. Chandrasekhar, *Radiative
Transfer*, Clarendon Press, Oxford (1950); Dover reprint (1960). -/
public theorem_wanted ambartsumian_chandrasekhar_h_function (ϖ₀ : ℝ) (hϖ₀ : 0 < ϖ₀)
    (hϖ₁ : ϖ₀ ≤ 1) :
    let Ψ : ℝ := ϖ₀ / 2
    let IsH : (ℝ → ℝ) → Prop := fun H =>
      ContinuousOn H (Set.Icc 0 1) ∧
      ∀ μ ∈ Set.Icc (0 : ℝ) 1,
        H μ = 1 + μ * H μ * ∫ μ' in (0 : ℝ)..1, Ψ * H μ' / (μ + μ')
    ∃ H : ℝ → ℝ, IsH H ∧ (∫ μ in (0 : ℝ)..1, Ψ * H μ) = 1 - Real.sqrt (1 - ϖ₀) ∧
      (∀ H' : ℝ → ℝ, IsH H' → (∫ μ in (0 : ℝ)..1, Ψ * H' μ) = 1 - Real.sqrt (1 - ϖ₀) →
        ∀ μ ∈ Set.Icc (0 : ℝ) 1, H' μ = H μ) ∧
      (let S : ℝ → ℝ → ℝ := fun μ μ₀ => ϖ₀ * H μ * H μ₀ / (1 / μ + 1 / μ₀)
        ∀ μ ∈ Set.Ioc (0 : ℝ) 1, ∀ μ₀ ∈ Set.Ioc (0 : ℝ) 1,
          H μ = 1 + (1 / 2) * (∫ μ' in (0 : ℝ)..1, S μ μ' / μ') ∧
          (1 / μ + 1 / μ₀) * S μ μ₀ =
            ϖ₀ * (1 + (1 / 2) * ∫ μ'' in (0 : ℝ)..1, S μ μ'' / μ'') *
              (1 + (1 / 2) * ∫ μ' in (0 : ℝ)..1, S μ' μ₀ / μ')) ∧
      (ϖ₀ = 1 → (∫ μ in (0 : ℝ)..1, H μ) = 2 ∧
        (∫ μ in (0 : ℝ)..1, μ * H μ) = 2 / Real.sqrt 3)

end WantedExt.Physics.RadiativeTransfer
