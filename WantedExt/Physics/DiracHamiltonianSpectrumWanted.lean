/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Real.Sqrt

/-! # Energy spectrum of the free Dirac Hamiltonian -/

open scoped Matrix

namespace WantedExt.Physics

/-- Energy spectrum of the free Dirac Hamiltonian at fixed momentum.

Let `σ₁ = !![0, 1; 1, 0]`, `σ₂ = !![0, -I; I, 0]`, `σ₃ = !![1, 0; 0, -1]` be the
Pauli matrices and let `γ⁰ = fromBlocks 1 0 0 (-1)` (that is, `diag(1, 1, -1, -1)`)
and `γʲ = fromBlocks 0 σⱼ (-σⱼ) 0` be the Dirac-representation gamma matrices on
`ℂ⁴`, indexed by `Fin 2 ⊕ Fin 2`. Put `β = γ⁰` and `αⱼ = γ⁰γʲ`. For `c > 0`,
`m ≥ 0` and `p ∈ ℝ³` let `H(p) = c ∑ pⱼαⱼ + mc²β` and
`E_p = √(c²|p|² + m²c⁴)`, and write `Λ±(p) = ½(1 ± H(p)/E_p)`. Then:

1. `β` and the `αⱼ` are Hermitian, each squares to `1`, and any two distinct ones
   anticommute. (`H(p)` acts on all of `ℂ⁴`: it is a total `4 × 4` operator, so every
   vector claim below quantifies over the whole space.)
2. `H(p)` is Hermitian, `tr H(p) = 0` and `H(p)² = E_p² 1`.
3. `E_p > 0` iff `m > 0` or `p ≠ 0`; in that case the eigenvalues of `H(p)` are
   exactly `E_p` and `-E_p`, each with a two-dimensional eigenspace, and `Λ±(p)` are
   the orthogonal projections onto them (idempotent, Hermitian, with range exactly the
   eigenspace). If `E_p = 0` then `H(p) = 0`, with a single four-dimensional
   `0`-eigenspace.
4. For `m > 0` and `ℏ > 0` (the positive reduced Planck constant; the source writes
   the phase with `/ℏ`, so positivity is the standing physical hypothesis), the plane
   waves `ψ(t, x) = u e^{i(p·x - Et)/ℏ}` with `u ≠ 0` solve
   `iℏ∂_tψ = -iℏc∑αⱼ∂ⱼψ + mc²βψ` exactly when `E = ±E_p` and `Λ±(p)u = u`; the
   positive energies `E_p` range over `[mc², ∞)` and the negative energies `-E_p`
   range over `(-∞, -mc²]` as `p` varies.

Sources: for the explicit matrix convention, *The Dirac Field*, Physics 529, Spring
2013, slide 2, "Explicit representations"
(https://www.sas.upenn.edu/~pgl/SMB/529/Lecture_notes/LN4_Dirac.pdf). Support:
"Dirac equation", Wikipedia, revision 1387836656, sections "Covariant formulation"
and "Plane wave solutions"
(https://en.wikipedia.org/w/index.php?title=Dirac_equation&oldid=1387836656);
"Plane-wave solutions to the Dirac equation", Wikipedia, revision 1354534173,
sections "Completeness" and "Energy eigenstate projection matrices"
(https://en.wikipedia.org/w/index.php?title=Plane-wave_solutions_to_the_Dirac_equation&oldid=1354534173).
The originals, P. A. M. Dirac, "The quantum theory of the electron", Proceedings of
the Royal Society of London A 117 (1928), 610–624 (doi:10.1098/rspa.1928.0023) and
P. A. M. Dirac, "A theory of electrons and protons", Proceedings of the Royal Society
of London A 126 (1930), 360–365 (doi:10.1098/rspa.1930.0013), are cited for
attribution only and were not consulted. -/
public theorem_wanted dirac_hamiltonian_spectrum (c m : ℝ) (hc : 0 < c) (hm : 0 ≤ m)
    (p : Fin 3 → ℝ) :
    let σ : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
      ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]
    let γ0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := Matrix.fromBlocks 1 0 0 (-1)
    let γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
      fun j => Matrix.fromBlocks 0 (σ j) (-σ j) 0
    let β := γ0
    let α : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := fun j => γ0 * γ j
    let Ep : (Fin 3 → ℝ) → ℝ :=
      fun p => Real.sqrt (c ^ 2 * ∑ j, (p j) ^ 2 + m ^ 2 * c ^ 4)
    let H : (Fin 3 → ℝ) → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
      fun p => (c : ℂ) • (∑ j, (p j : ℂ) • α j) + (m * c ^ 2 : ℂ) • β
    let Λpos : (Fin 3 → ℝ) → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
      fun p => (1 / 2 : ℂ) • (1 + (Ep p : ℂ)⁻¹ • H p)
    let Λneg : (Fin 3 → ℝ) → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
      fun p => (1 / 2 : ℂ) • (1 - (Ep p : ℂ)⁻¹ • H p)
    ((β.IsHermitian ∧ β * β = 1) ∧
      (∀ j, (α j).IsHermitian ∧ α j * α j = 1) ∧
      (∀ j, β * α j + α j * β = 0) ∧
      (∀ j k, j ≠ k → α j * α k + α k * α j = 0)) ∧
    ((H p).IsHermitian ∧ Matrix.trace (H p) = 0 ∧
      H p ^ 2 = (Ep p : ℂ) ^ 2 • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)) ∧
    ((0 < Ep p ↔ (0 < m ∨ p ≠ 0)) ∧
      (0 < Ep p →
        (∀ μ : ℂ, Module.End.HasEigenvalue (H p).toLin' μ ↔
          (μ = (Ep p : ℂ) ∨ μ = -(Ep p : ℂ))) ∧
        Module.finrank ℂ (Module.End.eigenspace (H p).toLin' (Ep p : ℂ)) = 2 ∧
        Module.finrank ℂ (Module.End.eigenspace (H p).toLin' (-(Ep p : ℂ))) = 2 ∧
        ((Λpos p * Λpos p = Λpos p ∧ (Λpos p).IsHermitian ∧
          (∀ x, Λpos p *ᵥ x ∈ Module.End.eigenspace (H p).toLin' (Ep p : ℂ)) ∧
          (∀ x ∈ Module.End.eigenspace (H p).toLin' (Ep p : ℂ), Λpos p *ᵥ x = x)) ∧
        (Λneg p * Λneg p = Λneg p ∧ (Λneg p).IsHermitian ∧
          (∀ x, Λneg p *ᵥ x ∈ Module.End.eigenspace (H p).toLin' (-(Ep p : ℂ))) ∧
          (∀ x ∈ Module.End.eigenspace (H p).toLin' (-(Ep p : ℂ)), Λneg p *ᵥ x = x)))) ∧
      (Ep p = 0 → H p = 0 ∧
        Module.finrank ℂ (Module.End.eigenspace (H p).toLin' 0) = 4)) ∧
    (0 < m → ∀ (ℏ : ℝ), 0 < ℏ →
      (∀ (u : Fin 2 ⊕ Fin 2 → ℂ), u ≠ 0 → ∀ E : ℝ,
        let ψ : ℝ → (Fin 3 → ℝ) → (Fin 2 ⊕ Fin 2 → ℂ) :=
          fun t x => Complex.exp (Complex.I * (((p ⬝ᵥ x - E * t) / ℏ : ℝ) : ℂ)) • u
        (∀ t x, (Complex.I * (ℏ : ℂ)) • deriv (fun t => ψ t x) t =
          -(Complex.I * ((ℏ * c : ℝ) : ℂ)) •
              (∑ j, α j *ᵥ deriv (fun s => ψ t (Function.update x j s)) (x j)) +
            ((m * c ^ 2 : ℝ) : ℂ) • β *ᵥ ψ t x) ↔
          ((E = Ep p ∧ Λpos p *ᵥ u = u) ∨ (E = -Ep p ∧ Λneg p *ᵥ u = u))) ∧
      Set.range Ep = Set.Ici (m * c ^ 2) ∧
      Set.range (fun q => -Ep q) = Set.Iic (-(m * c ^ 2)))

end WantedExt.Physics
