/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Domains.Chemistry.StabilityOfMatter.CoulombHamiltonian

/-! # Kato–Rellich self-adjointness of molecular Coulomb Hamiltonians -/

@[expose] public section

namespace WantedExt.Chemistry.StabilityOfMatter

open Domains.Chemistry.StabilityOfMatter

open MeasureTheory

/-- The full Laplacian `∑ᵢ Δᵢ` applied spin component by spin component. -/
noncomputable def fullLaplacian {n q : ℕ} (φ : SpinWaveFn n q) : SpinWaveFn n q :=
  fun σ x => ∑ i : Fin n, laplacianAt i (φ σ) x

/-- **Kato's theorem.** Hartree units; `n` particles of masses `mᵢ > 0`, charges `eᵢ`, `q ≥ 1`
spin states, `K` clamped charges `Zₖ` at `Rₖ`, constant `U`; `H = ∑ᵢ -(1/(2mᵢ)) Δᵢ + W`. There is
a self-adjoint operator `T` on `L²((ℝ³ × {1, …, q})ⁿ)` whose graph is the closure of the graph of
`H` on `C_c^∞` (so `H` is essentially self-adjoint on `C_c^∞`) and whose domain is `H²`, the
domain of the closure of `Δ` on `C_c^∞`; `H` is bounded below; `W` has relative bound `0`:
for each `ε > 0` some `C_ε` gives `‖Wψ‖ ≤ ε ‖Δψ‖ + C_ε ‖ψ‖`; and every permutation of identical
particles (equal masses and charges), acting jointly on positions and spins, maps the graph to
itself, so subspaces of prescribed permutation symmetry reduce `T`.

Sources: T. Kato, Fundamental Properties of Hamiltonian Operators of Schrödinger Type, Trans.
Amer. Math. Soc. 70 (1951), 195–211, https://doi.org/10.2307/1990366; T. Kato, Perturbation
Theory for Linear Operators, Springer, 1995, https://doi.org/10.1007/978-3-642-66282-9. -/
public theorem_wanted katoRellich_selfAdjoint_molecularHamiltonian :
    ∀ (n q K : ℕ) (m e : Fin n → ℝ) (Z : Fin K → ℝ) (R : Fin K → Fin 3 → ℝ) (U : ℝ),
      1 ≤ q → (∀ i, 0 < m i) →
      (∃ T : WaveSpace n q →ₗ.[ℂ] WaveSpace n q, IsSelfAdjoint T ∧
        (∀ f g : WaveSpace n q, (∃ h : f ∈ T.domain, T ⟨f, h⟩ = g) ↔
          InClosureGraph IsTestFunction (coulombAction m e Z R U) f g) ∧
        (∀ f : WaveSpace n q, f ∈ T.domain ↔
          ∃ g, InClosureGraph IsTestFunction fullLaplacian f g)) ∧
      (∃ c : ℝ, ∀ φ : SpinWaveFn n q, IsTestFunction φ →
        c * normSq φ ≤ energyExpectation (coulombAction m e Z R U) φ) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ φ : SpinWaveFn n q, IsTestFunction φ →
        eLpNorm (fun p => (coulombPotential e Z R U p.2 : ℂ) * onConfig φ p) 2 (configMeasure n q) ≤
          ENNReal.ofReal ε * eLpNorm (onConfig (fullLaplacian φ)) 2 (configMeasure n q) +
            ENNReal.ofReal C * eLpNorm (onConfig φ) 2 (configMeasure n q)) ∧
      (∀ π : Equiv.Perm (Fin n), m ∘ ⇑π = m → e ∘ ⇑π = e →
        ∀ f g f' g' : WaveSpace n q, InClosureGraph IsTestFunction (coulombAction m e Z R U) f g →
          (⇑f' =ᵐ[configMeasure n q] fun p => f (p.1 ∘ ⇑π, p.2 ∘ ⇑π)) →
          (⇑g' =ᵐ[configMeasure n q] fun p => g (p.1 ∘ ⇑π, p.2 ∘ ⇑π)) →
          InClosureGraph IsTestFunction (coulombAction m e Z R U) f' g')

end WantedExt.Chemistry.StabilityOfMatter
