/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Chemistry.Quantum.FinitePostulates
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Time-averaged macroscopic deviation for a Hamiltonian without resonances -/

open Filter Topology Matrix

namespace WantedExt.Physics

/-- Let the energy shell be `EuclideanSpace ℂ (Fin D)` with `0 < D`, and let `H` be a Hermitian
matrix with orthonormal eigenbasis `φ` and real eigenvalues `E`, so `H *ᵥ φ α = E α • φ α`.
Assume `H` has no resonances: `E α - E β = E α' - E β'` only if `α = α'` and `β = β'`, or
`α = β` and `α' = β'` (in particular the eigenvalues are pairwise distinct). Let `P` be an
orthogonal projection (`P * P = P`, `P` Hermitian) of rank `d`, with matrix elements
`Pm α β = ⟪φ α, P φ β⟫`, and let
`F = (⨆ α ≠ β, ‖Pm α β‖ ^ 2) + ⨆ α, (re (Pm α α) - d / D) ^ 2`, where the first supremum is `0`
when `D = 1` (a real supremum over an empty index). For a unit vector `ψ₀`, let
`ψ t = exp (-t • (I • H)) ψ₀` (units with `ħ = 1`; the propagator of
`Chemistry.Quantum.unitary_time_evolution`), `c α = ⟪φ α, ψ₀⟫` and `w t = ‖P ψ t‖ ^ 2`. Then:

1. `T⁻¹ * ∫ t in 0..T, w t` tends to `∑ α, ‖c α‖ ^ 2 * re (Pm α α)` as `T → ∞`;
2. `T⁻¹ * ∫ t in 0..T, (w t - d / D) ^ 2` tends to
   `(∑ α, ‖c α‖ ^ 2 * (re (Pm α α) - d / D)) ^ 2 + ∑ α ≠ β, ‖c α‖ ^ 2 * ‖c β‖ ^ 2 * ‖Pm α β‖ ^ 2`,
   and this limit is at most `F`.

The diagonal elements `Pm α α` are real because `P` is Hermitian; the statement uses their real
parts. The bound holds uniformly in the initial state `ψ₀`.

Sources: J. von Neumann, *Beweis des Ergodensatzes und des H-Theorems in der neuen Mechanik*,
Zeitschrift für Physik 57 (1929), 30–70 (English translation by R. Tumulka, The European Physical
Journal H 35 (2010), 201–237), Section 2.3, equations (72)–(78), with the bound at (79)–(82),
in the numbering of the translation, arXiv:1003.2133v2; S. Goldstein, J. L. Lebowitz,
R. Tumulka and N. Zanghì, *Long-time behavior of macroscopic quantum systems*, The European
Physical Journal H 35 (2010), 173–200, equations (15)–(20). -/
public theorem_wanted timeAverage_macroscopicDeviation_of_noResonances {D : ℕ} (hD : 0 < D)
    (H : Matrix (Fin D) (Fin D) ℂ) (hH : H.IsHermitian)
    (φ : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))) (E : Fin D → ℝ)
    (hφ : ∀ α, H *ᵥ (φ α).ofLp = (E α : ℂ) • (φ α).ofLp)
    (hRes : ∀ α β α' β' : Fin D, E α - E β = E α' - E β' →
      (α = α' ∧ β = β') ∨ (α = β ∧ α' = β'))
    (P : Matrix (Fin D) (Fin D) ℂ) (hPidem : P * P = P) (hPherm : P.IsHermitian)
    {d : ℕ} (hd : P.rank = d)
    (ψ₀ : EuclideanSpace ℂ (Fin D)) (hψ₀ : Quantum.FiniteState.IsNormalized ψ₀) :
    let Pm : Fin D → Fin D → ℂ := fun α β => inner ℂ (φ α) (WithLp.toLp 2 (P *ᵥ (φ β).ofLp))
    let F : ℝ := (⨆ p : {p : Fin D × Fin D // p.1 ≠ p.2}, ‖Pm p.1.1 p.1.2‖ ^ 2) +
      ⨆ α : Fin D, ((Pm α α).re - (d : ℝ) / D) ^ 2
    let ψ : ℝ → EuclideanSpace ℂ (Fin D) := fun t =>
      WithLp.toLp 2 (NormedSpace.exp (-t • (Complex.I • H)) *ᵥ ψ₀.ofLp)
    let c : Fin D → ℂ := fun α => inner ℂ (φ α) ψ₀
    let w : ℝ → ℝ := fun t => ‖WithLp.toLp 2 (P *ᵥ (ψ t).ofLp)‖ ^ 2
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, w t) atTop
        (𝓝 (∑ α, ‖c α‖ ^ 2 * (Pm α α).re)) ∧
      Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, (w t - (d : ℝ) / D) ^ 2) atTop
        (𝓝 ((∑ α, ‖c α‖ ^ 2 * ((Pm α α).re - (d : ℝ) / D)) ^ 2 +
          ∑ α, ∑ β with β ≠ α, ‖c α‖ ^ 2 * ‖c β‖ ^ 2 * ‖Pm α β‖ ^ 2)) ∧
      (∑ α, ‖c α‖ ^ 2 * ((Pm α α).re - (d : ℝ) / D)) ^ 2 +
          ∑ α, ∑ β with β ≠ α, ‖c α‖ ^ 2 * ‖c β‖ ^ 2 * ‖Pm α β‖ ^ 2 ≤ F

end WantedExt.Physics
