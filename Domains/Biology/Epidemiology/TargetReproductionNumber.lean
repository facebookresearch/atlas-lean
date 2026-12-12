/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Data.Matrix.Basic

/-!
# The target reproduction number

Let `K = [k_{ij}]` be a nonnegative next-generation matrix (`k_{ij}` is the expected number of new
infections of type `i` produced by one infected of type `j`), `R₀ = ρ(K)` its spectral radius, and
`S` a set of entries targeted by a control measure. `targetedPart K S` is the matrix `K_S` that
agrees with `K` on `S` and vanishes elsewhere. If `ρ(K - K_S) < 1`, the **target reproduction
number** is `T_S = ρ(K_S (I - K + K_S)⁻¹)` (`targetReproductionNumber`), the next-generation
reproduction number of the decomposition into the targeted infections `K_S` and the transfers
`I - (K - K_S)`. For a parameter `ω` entering `R₀`, the sensitivity index is `∂R₀/∂ω` and the
elasticity index `(∂R₀/∂ω) ω / R₀` (`elasticityIndex`).

Source: P. van den Driessche, "Reproduction numbers of infectious disease models", Infectious
Disease Modelling 2(3) (2017), 288–303, Sections 3 and 4.1–4.2,
<https://doi.org/10.1016/j.idm.2017.06.002>; M. G. Roberts and J. A. P. Heesterbeek, "A new method
for estimating the effort required to control an infectious disease", Proc. R. Soc. Lond. B 270
(2003), 1359–1364; Z. Shuai, J. A. P. Heesterbeek and P. van den Driessche, "Extending the type
reproduction number to infectious disease control targeting contacts between types", J. Math. Biol.
67 (2013), 1067–1082.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.TargetReproductionNumber

open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

variable {n : ℕ}

/-- The matrix `K_S` with `(K_S)_{ij} = k_{ij}` for `(i, j) ∈ S` and `0` otherwise. -/
noncomputable def targetedPart (K : Matrix (Fin n) (Fin n) ℝ) (S : Set (Fin n × Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => by classical exact if (i, j) ∈ S then K i j else 0

/-- The reproduction number `R₀ = ρ(K)` of a next-generation matrix `K`: the spectral radius of
`K`, as the next-generation reproduction number of the decomposition `F = K`, `V = I`. -/
noncomputable def reproductionNumber (K : Matrix (Fin n) (Fin n) ℝ) : ℝ := R0 K 1

/-- The **target reproduction number** `T_S = ρ(K_S (I - K + K_S)⁻¹)` for the targeted entries
`S`: the next-generation reproduction number of the targeted infections `K_S` against the transfers
`I - K + K_S`. It is meaningful when `ρ(K - K_S) < 1`. -/
noncomputable def targetReproductionNumber (K : Matrix (Fin n) (Fin n) ℝ)
    (S : Set (Fin n × Fin n)) : ℝ :=
  R0 (targetedPart K S) (1 - K + targetedPart K S)

/-- The **type reproduction number** `T_i = e_iᵀ K (I - (I - e_i e_iᵀ) K)⁻¹ e_i` of Roberts and
Heesterbeek for control targeting the infections produced by (the susceptibility of) type `i`, that
is, the row `i` of `K`. -/
noncomputable def typeReproductionNumberRow (K : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  (K * (1 - (1 - Matrix.single i i (1 : ℝ)) * K)⁻¹ : Matrix (Fin n) (Fin n) ℝ) i i

/-- The type reproduction number `T_i = e_iᵀ (I - K (I - e_i e_iᵀ))⁻¹ K e_i` for control targeting
the infections caused by (the infectiousness of) type `i`, that is, the column `i` of `K`. -/
noncomputable def typeReproductionNumberColumn (K : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  ((1 - K * (1 - Matrix.single i i (1 : ℝ)))⁻¹ * K : Matrix (Fin n) (Fin n) ℝ) i i

/-- The **elasticity index** `(∂R / ∂ω) ω / R` of a reproduction number `R`, viewed as a function
of the parameter `ω`: the relative change of `R` per relative change of `ω`. -/
noncomputable def elasticityIndex (R : ℝ → ℝ) (ω : ℝ) : ℝ := deriv R ω * ω / R ω

/-- The entries of `K_S` are those of `K` on `S` and zero elsewhere. -/
theorem targetedPart_apply (K : Matrix (Fin n) (Fin n) ℝ) (S : Set (Fin n × Fin n))
    (i j : Fin n) [Decidable ((i, j) ∈ S)] :
    targetedPart K S i j = if (i, j) ∈ S then K i j else 0 := by
  unfold targetedPart
  simp only [Matrix.of_apply]
  congr

/-- Targeting every entry gives `K_S = K`. -/
theorem targetedPart_univ (K : Matrix (Fin n) (Fin n) ℝ) :
    targetedPart K Set.univ = K := by
  ext i j
  simp [targetedPart_apply]

/-- Targeting every entry makes the target reproduction number the reproduction number of `K`. -/
theorem targetReproductionNumber_univ (K : Matrix (Fin n) (Fin n) ℝ) :
    targetReproductionNumber K Set.univ = reproductionNumber K := by
  simp [targetReproductionNumber, reproductionNumber, targetedPart_univ]

end Domains.Biology.Epidemiology.TargetReproductionNumber
