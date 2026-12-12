/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Function
public import Domains.Chemistry.ElectronicStructure.ElectronicStructureModels

/-! # Benguria–Brezis–Lieb theorem for Thomas–Fermi–von Weizsäcker theory -/

@[expose] public section

noncomputable section

namespace WantedExt.Chemistry.ElectronicStructure

open Domains.Chemistry.ElectronicStructure

open MeasureTheory

/-- `u = √ρ` is an admissible von Weizsäcker amplitude: `u ≥ 0` and `u ∈ H¹(ℝ³)` with weak
gradient `g` (components `g a`). The density is `ρ = u²`. -/
def IsTFWAmplitude (u : Position → ℝ) (g : Fin 3 → Position → ℝ) : Prop :=
  (∀ x, 0 ≤ u x) ∧
    HasWeakL2Derivatives coordinateDirection (fun x => (u x : ℂ)) (fun a x => (g a x : ℂ))

/-- The Thomas–Fermi–von Weizsäcker functional of `ρ = u²` with von Weizsäcker constant `A`:
`A ∫ |∇√ρ|² + γ_q ∫ ρ^{5/3} - ∫ V ρ + D(ρ, ρ) + U` (Hartree atomic units, `q` spin states). -/
def tfwFunctional (q : ℕ) (A : ℝ) {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → Position)
    (u : Position → ℝ) (g : Fin 3 → Position → ℝ) : ℝ :=
  A * ∫ x, ∑ a, g a x ^ 2 + thomasFermiConstant q * ∫ x, (u x ^ 2) ^ (5 / 3 : ℝ) -
    ∫ x, nuclearPotential Z R x * u x ^ 2 + coulombEnergy (fun x => u x ^ 2) (fun x => u x ^ 2) +
      nuclearRepulsion Z R

/-- The TFW energy `E^TFW(λ)`: the infimum of the TFW functional over admissible `√ρ` with
`∫ ρ = λ`. -/
def tfwEnergy (q : ℕ) (A : ℝ) {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → Position) (lam : ℝ) : ℝ :=
  sInf {E : ℝ | ∃ u g, IsTFWAmplitude u g ∧ ∫ x, u x ^ 2 = lam ∧
    E = tfwFunctional q A Z R u g}

/-- `(u, g)` is a minimizer for `E^TFW(λ)`: admissible, `∫ u² = λ`, energy `E^TFW(λ)`. -/
def IsTFWMinimizer (q : ℕ) (A : ℝ) {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → Position) (lam : ℝ)
    (u : Position → ℝ) (g : Fin 3 → Position → ℝ) : Prop :=
  IsTFWAmplitude u g ∧ ∫ x, u x ^ 2 = lam ∧ tfwFunctional q A Z R u g = tfwEnergy q A Z R lam

/-- The TFW Euler–Lagrange equation in weak form,
`-A Δu + (5/3 γ_q u^{4/3} - V + |·|⁻¹ * u² + μ) u = 0`, where `g` is the weak gradient of `u`:
for every compactly supported `C¹` test function `φ`,
`A ∫ ∇u · ∇φ + ∫ (5/3 γ_q (u²)^{2/3} - V + ∫ u(y)²/|· - y| dy + μ) u φ = 0`. -/
def TFWEulerLagrange (q : ℕ) (A : ℝ) {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → Position) (μ : ℝ)
    (u : Position → ℝ) (g : Fin 3 → Position → ℝ) : Prop :=
  ∀ φ : Position → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
    A * ∫ x, ∑ a, g a x * fderiv ℝ φ x (coordinateDirection a) +
      ∫ x, ((5 / 3) * thomasFermiConstant q * (u x ^ 2) ^ (2 / 3 : ℝ) - nuclearPotential Z R x +
        (∫ y, u y ^ 2 / dist x y) + μ) * u x * φ x = 0

/-- The Benguria–Brezis–Lieb theorem. Hartree atomic units, `q ≥ 1` spin states, von Weizsäcker
constant `A > 0`, `K ≥ 1` nuclei with charges `Zₖ > 0` at distinct `Rₖ`, `Z = ∑ₖ Zₖ`. There is
a critical electron number `λ_c` with `Z < λ_c < ∞` such that:
1. for `0 < λ ≤ λ_c`, `E^TFW(λ)` has a minimizer, the density `ρ = u²` of a minimizer is unique
   (a.e.), and every minimizer has a continuous, strictly positive representative `√ρ` solving
   `-A Δ√ρ + (5/3 γ_q ρ^{2/3} - V + |·|⁻¹ * ρ + μ) √ρ = 0` for some `μ ≥ 0`;
2. for `λ > λ_c` there is no minimizer and `E^TFW(λ) = E^TFW(λ_c)`;
3. `λ ↦ E^TFW(λ)` is convex and nonincreasing on `[0, ∞)` and strictly decreasing on
   `[0, λ_c]`.
No claim about binding of several nuclei is made.

Sources: R. Benguria, H. Brezis and E. H. Lieb, *The Thomas-Fermi-von Weizsäcker theory of
atoms and molecules*, Communications in Mathematical Physics 79 (1981), no. 2, 167–180,
https://doi.org/10.1007/bf01942059. -/
public theorem_wanted benguria_brezis_lieb_tfw (q : ℕ) (hq : 1 ≤ q) (A : ℝ) (hA : 0 < A)
    (K : ℕ) (hK : 1 ≤ K) (Z : Fin K → ℝ) (hZ : ∀ k, 0 < Z k) (R : Fin K → Position)
    (hR : Function.Injective R) :
    ∃ lamc : ℝ, ∑ k, Z k < lamc ∧
      (∀ lam : ℝ, 0 < lam → lam ≤ lamc →
        (∃ u g, IsTFWMinimizer q A Z R lam u g) ∧
        (∀ u₁ g₁ u₂ g₂, IsTFWMinimizer q A Z R lam u₁ g₁ → IsTFWMinimizer q A Z R lam u₂ g₂ →
          (fun x => u₁ x ^ 2) =ᵐ[volume] fun x => u₂ x ^ 2) ∧
        ∀ u g, IsTFWMinimizer q A Z R lam u g →
          ∃ w : Position → ℝ, Continuous w ∧ u =ᵐ[volume] w ∧ (∀ x, 0 < w x) ∧
            ∃ μ : ℝ, 0 ≤ μ ∧ TFWEulerLagrange q A Z R μ w g) ∧
      (∀ lam : ℝ, lamc < lam →
        (¬ ∃ u g, IsTFWMinimizer q A Z R lam u g) ∧
          tfwEnergy q A Z R lam = tfwEnergy q A Z R lamc) ∧
      ConvexOn ℝ (Set.Ici 0) (tfwEnergy q A Z R) ∧ AntitoneOn (tfwEnergy q A Z R) (Set.Ici 0) ∧
      StrictAntiOn (tfwEnergy q A Z R) (Set.Icc 0 lamc)

end WantedExt.Chemistry.ElectronicStructure
