/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.PosDef
public import MathlibExt.LinearAlgebra.Matrix.PartialTrace

/-!
# Density matrices, pure states and reduced states

A **density matrix** (a mixed state) on `ℂ^ι`, for a finite index type `ι`, is a complex
`ι × ι` matrix that is positive semidefinite and has trace one: `Matrix.IsDensityMatrix`.

Main results:

* `Matrix.isDensityMatrix_vecMulVec_star`: for a unit vector `ψ`, the pure state `|ψ⟩⟨ψ|`, the
  matrix with entries `ψ i * star (ψ j)`, is a density matrix;
* `Matrix.vecMulVec_smul_star_smul`: the pure state does not change when `ψ` is multiplied by a
  scalar of norm one;
* `Matrix.IsDensityMatrix.partialTraceLeft`, `Matrix.IsDensityMatrix.partialTraceRight`: the
  reduced states of a density matrix on a product index are density matrices;
* `Matrix.IsDensityMatrix.mul_mul_conjTranspose`: conjugation by an isometry, possibly
  rectangular, maps density matrices to density matrices;
* `Matrix.isDensityMatrix_inv_trace_smul`: a nonzero positive semidefinite matrix divided by its
  trace is a density matrix;
* `Matrix.isDensityMatrix_pure_reduced_states`: all of the above in one statement, with the trace
  and positivity of the partial traces and the partial trace of a Kronecker product.

## References

* R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6 (2026), §15.1, p. 127, and
  §18.3, p. 158.
-/

@[expose] public section

open scoped ComplexOrder Matrix

open MathlibExt.LinearAlgebra.Matrix.PartialTrace

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Density matrix.** A complex square matrix `ρ`, indexed by a finite type `ι`, is a density
matrix (a mixed state on `ℂ^ι`) when it is positive semidefinite and has trace one. For empty `ι`
the only matrix has trace zero, so there is no density matrix.

Source: R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6 (2026), §15.1, p. 127,
which identifies the density matrices with the positive semidefinite matrices of trace one. -/
def IsDensityMatrix (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/- **Pure states are density matrices.** For a unit vector `ψ : ι → ℂ`, with
`star ψ ⬝ᵥ ψ = ∑ i, conj (ψ i) * ψ i = 1`, the pure state `|ψ⟩⟨ψ|`, the matrix with entries
`ψ i * conj (ψ j)`, is a density matrix.

Source: R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6 (2026), §15.1, p. 127,
where a pure state is represented by the outer product of its vector with itself. -/
theorem isDensityMatrix_vecMulVec_star {ψ : ι → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    (vecMulVec ψ (star ψ)).IsDensityMatrix :=
  ⟨posSemidef_vecMulVec_self_star ψ, by rw [trace_vecMulVec, dotProduct_comm, hψ]⟩

omit [Fintype ι] in
/- **A phase does not change a pure state.** For every `ψ : ι → ℂ` and every complex `c` with
`‖c‖ = 1`, the matrices `|cψ⟩⟨cψ|` and `|ψ⟩⟨ψ|` are equal. -/
theorem vecMulVec_smul_star_smul {c : ℂ} (hc : ‖c‖ = 1) (ψ : ι → ℂ) :
    vecMulVec (c • ψ) (star (c • ψ)) = vecMulVec ψ (star ψ) := by
  have hcc : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    simp
  ext i j
  simp only [vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul']
  linear_combination (ψ i * star (ψ j)) * hcc

/- **Reduced states, tracing out the first factor.** If `ρ` is a density matrix indexed by
`ι × κ`, its partial trace over `ι`, with entries `∑ i, ρ (i, k) (i, k')`, is a density matrix.

Source: R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6 (2026), §18.3, p. 158,
where the second party's local state is obtained from a bipartite state by tracing out the first
party's system. -/
theorem IsDensityMatrix.partialTraceLeft {ρ : Matrix (ι × κ) (ι × κ) ℂ}
    (hρ : ρ.IsDensityMatrix) : (partialTraceLeft ρ).IsDensityMatrix :=
  ⟨posSemidef_partialTraceLeft hρ.1, trace_partialTraceLeft_of_trace_eq_one hρ.2⟩

/- **Reduced states, tracing out the second factor.** If `ρ` is a density matrix indexed by
`ι × κ`, its partial trace over `κ`, with entries `∑ k, ρ (i, k) (i', k)`, is a density
matrix.

Source: R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6 (2026), §18.3, p. 158,
where tracing out the second party's system from a bipartite state, mixed or pure, gives the first
party's local density matrix. -/
theorem IsDensityMatrix.partialTraceRight {ρ : Matrix (ι × κ) (ι × κ) ℂ}
    (hρ : ρ.IsDensityMatrix) : (partialTraceRight ρ).IsDensityMatrix :=
  ⟨posSemidef_partialTraceRight hρ.1, trace_partialTraceRight_of_trace_eq_one hρ.2⟩

/- **Conjugation by an isometry.** If `ρ` is a density matrix indexed by `ι` and
`V : Matrix κ ι ℂ` is an isometry, `Vᴴ * V = 1`, possibly rectangular, then `V * ρ * Vᴴ` is a
density matrix indexed by `κ`. -/
theorem IsDensityMatrix.mul_mul_conjTranspose [DecidableEq ι] {ρ : Matrix ι ι ℂ}
    (hρ : ρ.IsDensityMatrix) {V : Matrix κ ι ℂ} (hV : Vᴴ * V = 1) :
    (V * ρ * Vᴴ).IsDensityMatrix :=
  ⟨hρ.1.mul_mul_conjTranspose_same V, by rw [trace_mul_cycle, hV, one_mul, hρ.2]⟩

/- **Normalization.** A nonzero positive semidefinite complex matrix `P` divided by its trace,
`(trace P)⁻¹ • P`, is a density matrix. -/
theorem isDensityMatrix_inv_trace_smul {P : Matrix ι ι ℂ} (hP : P.PosSemidef) (hP0 : P ≠ 0) :
    ((P.trace)⁻¹ • P).IsDensityMatrix := by
  have htr : P.trace ≠ 0 := fun h ↦ hP0 ((PosSemidef.trace_eq_zero_iff hP).mp h)
  refine ⟨hP.smul (inv_nonneg.mpr hP.trace_nonneg), ?_⟩
  rw [trace_smul, smul_eq_mul, inv_mul_cancel₀ htr]

open scoped Kronecker in
/-- **Density matrices, pure states and reduced states.** Let `ι`, `κ` and `μ` be finite index
types. A density matrix (a mixed state) on `ℂ^ι` is a complex `ι × ι` matrix that is positive
semidefinite with trace one (`Matrix.IsDensityMatrix`). Then:

* for a unit vector `ψ` (`star ψ ⬝ᵥ ψ = 1`), the pure state `|ψ⟩⟨ψ|`, the matrix with entries
  `ψ i * conj (ψ j)`, is a density matrix, and it does not change when `ψ` is multiplied by a
  scalar of norm one;
* for `ρ` indexed by `ι × κ`, the reduced states, the partial traces over `κ` (with entries
  `∑ k, ρ (i, k) (i', k)`) and over `ι` (with entries `∑ i, ρ (i, k) (i, k')`), preserve the trace
  and positive semidefiniteness, hence map density matrices to density matrices;
* the partial trace over `κ` of a Kronecker product is `partialTraceRight (A ⊗ₖ B) = trace B • A`;
* conjugation `ρ ↦ V * ρ * Vᴴ` by a possibly rectangular isometry `V : Matrix μ ι ℂ`
  (`Vᴴ * V = 1`) maps density matrices to density matrices;
* a nonzero positive semidefinite matrix `P` normalizes to the density matrix `(trace P)⁻¹ • P`.

Source: R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6 (2026), §15.1, p. 127
(density matrices as the positive semidefinite matrices of trace one, and pure states as outer
products), and §18.3, p. 158 (local states of a bipartite state by tracing out the other party). -/
theorem isDensityMatrix_pure_reduced_states {μ : Type*} [Fintype μ] [DecidableEq ι] :
    (∀ ρ : Matrix ι ι ℂ, ρ.IsDensityMatrix ↔ ρ.PosSemidef ∧ ρ.trace = 1) ∧
    (∀ ψ : ι → ℂ, star ψ ⬝ᵥ ψ = 1 → (vecMulVec ψ (star ψ)).IsDensityMatrix) ∧
    (∀ c : ℂ, ‖c‖ = 1 → ∀ ψ : ι → ℂ,
      vecMulVec (c • ψ) (star (c • ψ)) = vecMulVec ψ (star ψ)) ∧
    (∀ ρ : Matrix (ι × κ) (ι × κ) ℂ,
      (partialTraceRight ρ).trace = ρ.trace ∧ (partialTraceLeft ρ).trace = ρ.trace ∧
      (ρ.PosSemidef → (partialTraceRight ρ).PosSemidef ∧ (partialTraceLeft ρ).PosSemidef) ∧
      (ρ.IsDensityMatrix →
        (partialTraceRight ρ).IsDensityMatrix ∧ (partialTraceLeft ρ).IsDensityMatrix)) ∧
    (∀ (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ), partialTraceRight (A ⊗ₖ B) = B.trace • A) ∧
    (∀ ρ : Matrix ι ι ℂ, ρ.IsDensityMatrix → ∀ V : Matrix μ ι ℂ, Vᴴ * V = 1 →
      (V * ρ * Vᴴ).IsDensityMatrix) ∧
    (∀ P : Matrix ι ι ℂ, P.PosSemidef → P ≠ 0 → ((P.trace)⁻¹ • P).IsDensityMatrix) :=
  ⟨fun _ => Iff.rfl, fun _ hψ => isDensityMatrix_vecMulVec_star hψ,
    fun _ hc ψ => vecMulVec_smul_star_smul hc ψ,
    fun _ => ⟨trace_partialTraceRight _, trace_partialTraceLeft _,
      fun h => ⟨posSemidef_partialTraceRight h, posSemidef_partialTraceLeft h⟩,
      fun h => ⟨h.partialTraceRight, h.partialTraceLeft⟩⟩,
    partialTraceRight_kronecker,
    fun _ hρ _ hV => hρ.mul_mul_conjTranspose hV,
    fun _ hP hP0 => isDensityMatrix_inv_trace_smul hP hP0⟩

end Matrix
