/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Domains.Chemistry.MolecularDynamics.MolecularDynamicsModels

/-!
# Quantum molecular virial theorem

For a molecular ground state with clamped nuclei, `2⟨T⟩ + ⟨V⟩ = -∑_A R_A · ∇_{R_A} E(R)`; at an
equilibrium geometry `E = -⟨T⟩ = ½⟨V⟩`.

## Conventions

* Atomic units; `N` electrons with spin on antisymmetric wavefunctions; nuclei of charges
  `Z_A > 0` at distinct positions `R_A`; `H(R) = T + V_R` includes the nuclear repulsion, so
  `V_R = electronicPotential Z R + nuclearRepulsion Z R` and `E(R) = inf σ(H(R))`.
* `⟨V⟩ = ∑_s ∫ V_R(x) |ψ(x; s)|² dx` and `⟨T⟩ = Re ⟪ψ, H(R) ψ⟫ - ⟨V⟩`, which is
  `⟪ψ, T ψ⟫` for `ψ ∈ dom H(R) = H²` (the Coulomb potential is `T`-bounded).
* `R_A · ∇_{R_A} E` is `∑ₐ R_{A,a} ∂E/∂R_{A,a}`, with `∂E/∂R_{A,a}` the Fréchet derivative applied
  to the unit vector of coordinate `a` of nucleus `A`.

## Sources

* V. Fock, *Bemerkung zum Virialsatz*, Zeitschrift für Physik 63 (1930) 855–858,
  https://doi.org/10.1007/bf01339281.
* J. C. Slater, *The Virial and Molecular Structure*, The Journal of Chemical Physics 1 (1933)
  687–691, https://doi.org/10.1063/1.1749227.
* Per-Olov Löwdin, *Scaling problem, virial theorem, and connected relations in quantum
  mechanics*, Journal of Molecular Spectroscopy 3 (1959) 46–66,
  https://doi.org/10.1016/0022-2852(59)90006-2.
-/

@[expose] public section

noncomputable section

namespace WantedExt.Chemistry.MolecularDynamics

open Domains.Chemistry.MolecularDynamics

open MeasureTheory
open scoped InnerProductSpace

/-- **Molecular virial theorem.** Suppose that at distinct nuclear positions `R` the ground-state
energy `E(R) = inf σ(H(R))` is an eigenvalue with normalized antisymmetric eigenfunction `ψ`, and
that `E` is differentiable at `R` with derivative `D`. Then
`2⟨T⟩ + ⟨V⟩ = -∑_A R_A · ∇_{R_A} E(R)`; consequently `⟨T⟩ = -E(R) - ∑_A R_A · ∇_{R_A} E(R)` and
`⟨V⟩ = 2E(R) + ∑_A R_A · ∇_{R_A} E(R)`; at a critical point of `E`, `2⟨T⟩ = -⟨V⟩` and
`E = -⟨T⟩`. Moreover `∑_A ∇_{R_A} E = 0` (translation invariance), so the right side is unchanged
by translating all nuclei, and it vanishes for a single atom.

Sources: V. Fock, *Bemerkung zum Virialsatz*, Zeitschrift für Physik 63 (1930) 855–858,
https://doi.org/10.1007/bf01339281; J. C. Slater, *The Virial and Molecular Structure*, The
Journal of Chemical Physics 1 (1933) 687–691, https://doi.org/10.1063/1.1749227; Per-Olov
Löwdin, *Scaling problem, virial theorem, and connected relations in quantum mechanics*, Journal
of Molecular Spectroscopy 3 (1959) 46–66, https://doi.org/10.1016/0022-2852(59)90006-2. -/
public theorem_wanted quantum_molecular_virial (N K : ℕ) (Z : Fin K → ℝ) (hZ : ∀ A, 0 < Z A)
    (W : Submodule ℂ (Lp ℂ 2 (spinMeasure N))) (hW : ∀ ψ, ψ ∈ W ↔ IsAntisymmetric ψ)
    (H : (Fin K → Fin 3 → ℝ) → Lp ℂ 2 (spinMeasure N) →ₗ.[ℂ] Lp ℂ 2 (spinMeasure N))
    (hH : ∀ R, Function.Injective R → IsSpinSchrodingerOperator
      (fun x => electronicPotential Z R x + nuclearRepulsion Z R) (H R))
    (E : (Fin K → Fin 3 → ℝ) → ℝ)
    (hE : ∀ R, Function.Injective R → IsGLB (relSpectrum (H R) W) (E R))
    (R : Fin K → Fin 3 → ℝ) (hR : Function.Injective R)
    (ψ : (H R).domain) (hψ : ψ ∈ relEigenspace (H R) W (E R))
    (hψn : ‖(ψ : Lp ℂ 2 (spinMeasure N))‖ = 1)
    (D : (Fin K → Fin 3 → ℝ) →L[ℝ] ℝ) (hD : HasFDerivAt E D R) :
    let Vexp : ℝ := ∫ z, (electronicPotential Z R z.1 + nuclearRepulsion Z R) *
      ‖(ψ : Lp ℂ 2 (spinMeasure N)) z‖ ^ 2 ∂(spinMeasure N)
    let Texp : ℝ := (⟪(ψ : Lp ℂ 2 (spinMeasure N)), H R ψ⟫_ℂ).re - Vexp
    let virial : ℝ := ∑ A, ∑ a, R A a * D (Pi.single A (Pi.single a 1))
    2 * Texp + Vexp = -virial ∧
      Texp = -E R - virial ∧
      Vexp = 2 * E R + virial ∧
      (D = 0 → 2 * Texp = -Vexp ∧ E R = -Texp) ∧
      ∀ a : Fin 3, ∑ A, D (Pi.single A (Pi.single a 1)) = 0

end WantedExt.Chemistry.MolecularDynamics
