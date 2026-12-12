/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Domains.Chemistry.MolecularDynamics.MolecularDynamicsModels

/-!
# Hellmann–Feynman theorem for molecular forces

The derivative of an eigenvalue with respect to a parameter is the expectation value of the
derivative of the Hamiltonian; for molecules, the force on each clamped nucleus is the classical
electrostatic force of the electron density and the other nuclei.

## Conventions

* Part 1: `H(λ) = H₀ + V(λ)` with `H₀` self-adjoint and `V(λ)` bounded self-adjoint, norm
  differentiable at `λ₀`; eigenvalues are real. In Lean the parameter `λ` is written `l` and
  `λ₀` is `s₀`, since `λ` is reserved syntax.
* Part 2: atomic units, `N` electrons with spin on antisymmetric wavefunctions, nuclei of charges
  `Z_A > 0` at distinct positions `R_A`. `E(R) = inf σ(H_e(R)) + ∑_{A<B} Z_A Z_B / |R_A - R_B|`.
  The electron-density integral `Z_A ∫ ρ(x) (x - R_A) / |x - R_A|³ dx` (with `ρ` normalized to
  `N`) is written as the equal expectation
  `∑_s ∫ |ψ(x; s)|² ∑ᵢ Z_A (xᵢ - R_A) / |xᵢ - R_A|³ dx`, componentwise; `∂E/∂R_{A,a}` is the
  Fréchet derivative applied to the unit vector of coordinate `a` of nucleus `A`.

## Sources

* R. P. Feynman, *Forces in Molecules*, Physical Review 56 (1939) 340–343,
  https://doi.org/10.1103/physrev.56.340.
-/

@[expose] public section

noncomputable section

namespace WantedExt.Chemistry.MolecularDynamics

open Domains.Chemistry.MolecularDynamics

open MeasureTheory Filter Topology
open scoped InnerProductSpace

/-- **Hellmann–Feynman, abstract form.** Let `H₀` be self-adjoint, `I ⊆ ℝ` open, `V(λ)` bounded
self-adjoint for `λ ∈ I` and differentiable in operator norm at `λ₀ ∈ I` with derivative `V'`.
If `(H₀ + V(λ)) ψ(λ) = E(λ) ψ(λ)` with `ψ(λ) ∈ dom H₀`, `‖ψ(λ)‖ = 1` for `λ ∈ I`, and
`ψ(λ) → ψ(λ₀)`, then `E` is differentiable at `λ₀` with `E'(λ₀) = ⟪ψ(λ₀), V'(λ₀) ψ(λ₀)⟫`.

Sources: R. P. Feynman, *Forces in Molecules*, Physical Review 56 (1939) 340–343,
https://doi.org/10.1103/physrev.56.340. -/
public theorem_wanted hellmann_feynman {𝓗 : Type*} [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗] (H₀ : 𝓗 →ₗ.[ℂ] 𝓗) (hH₀ : IsSelfAdjoint H₀)
    (I : Set ℝ) (hI : IsOpen I) (s₀ : ℝ) (hs₀ : s₀ ∈ I) (V : ℝ → 𝓗 →L[ℂ] 𝓗)
    (hV : ∀ l ∈ I, IsSelfAdjoint (V l)) (V' : 𝓗 →L[ℂ] 𝓗) (hV' : HasDerivAt V V' s₀)
    (E : ℝ → ℝ) (ψ : ℝ → 𝓗)
    (hψ : ∀ l ∈ I, ∃ hd : ψ l ∈ H₀.domain, H₀ ⟨ψ l, hd⟩ + V l (ψ l) = (E l : ℂ) • ψ l)
    (hψn : ∀ l ∈ I, ‖ψ l‖ = 1) (hψc : ContinuousAt ψ s₀) :
    HasDerivAt (fun l => (E l : ℂ)) ⟪ψ s₀, V' (ψ s₀)⟫_ℂ s₀

/-- **Hellmann–Feynman electrostatic theorem.** At distinct nuclear positions `R⁰`, suppose
`inf σ(H_e(R⁰))` is an eigenvalue, let `ψ` be any normalized ground state, and suppose
`E(R) = inf σ(H_e(R)) + ∑_{A<B} Z_A Z_B / |R_A - R_B|` is differentiable at `R⁰`. Then for every
nucleus `A`,
`-∇_{R_A} E(R⁰) = Z_A ∫ ρ(x) (x - R⁰_A) / |x - R⁰_A|³ dx +
  ∑_{B ≠ A} Z_A Z_B (R⁰_A - R⁰_B) / |R⁰_A - R⁰_B|³`.

Sources: R. P. Feynman, *Forces in Molecules*, Physical Review 56 (1939) 340–343,
https://doi.org/10.1103/physrev.56.340. -/
public theorem_wanted hellmann_feynman_molecular_forces (N K : ℕ) (Z : Fin K → ℝ)
    (hZ : ∀ A, 0 < Z A) (W : Submodule ℂ (Lp ℂ 2 (spinMeasure N)))
    (hW : ∀ ψ, ψ ∈ W ↔ IsAntisymmetric ψ)
    (H : (Fin K → Fin 3 → ℝ) → Lp ℂ 2 (spinMeasure N) →ₗ.[ℂ] Lp ℂ 2 (spinMeasure N))
    (hH : ∀ R, Function.Injective R → IsSpinSchrodingerOperator (electronicPotential Z R) (H R))
    (Eel : (Fin K → Fin 3 → ℝ) → ℝ)
    (hEel : ∀ R, Function.Injective R → IsGLB (relSpectrum (H R) W) (Eel R))
    (R₀ : Fin K → Fin 3 → ℝ) (hR₀ : Function.Injective R₀)
    (ψ : (H R₀).domain) (hψ : ψ ∈ relEigenspace (H R₀) W (Eel R₀))
    (hψn : ‖(ψ : Lp ℂ 2 (spinMeasure N))‖ = 1)
    (D : (Fin K → Fin 3 → ℝ) →L[ℝ] ℝ)
    (hD : HasFDerivAt (fun R => Eel R + nuclearRepulsion Z R) D R₀) :
    ∀ (A : Fin K) (a : Fin 3),
      -D (Pi.single A (Pi.single a 1)) =
        (∫ z, ‖(ψ : Lp ℂ 2 (spinMeasure N)) z‖ ^ 2 *
          ∑ i, Z A * (z.1 i a - R₀ A a) / dist3 (z.1 i) (R₀ A) ^ 3 ∂(spinMeasure N)) +
        ∑ B, if B ≠ A then Z A * Z B * (R₀ A a - R₀ B a) / dist3 (R₀ A) (R₀ B) ^ 3 else 0

end WantedExt.Chemistry.MolecularDynamics
