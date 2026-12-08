/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Chemistry.MacroscopicDeviationTimeAverage
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
/-!
# Tests of macroscopic deviation time averages

The two-level example has energies zero and one, a rank-one projection with all matrix
entries equal to one half, and initial amplitudes three fifths and four fifths. It checks
both limits, including the nonzero mean-square deviation, and the uniform bound.
The one-dimensional example checks the empty off-diagonal supremum.

## Main results

`PhyslibExtTest.Chemistry.MacroscopicDeviationTimeAverage.two_level_time_averages` checks the
oscillating two-level example.
`PhyslibExtTest.Chemistry.MacroscopicDeviationTimeAverage.one_level_time_averages`
checks the one-dimensional case.

The private data and checks are
`PhyslibExtTest.Chemistry.MacroscopicDeviationTimeAverage.energy`,
`PhyslibExtTest.Chemistry.MacroscopicDeviationTimeAverage.hamiltonian`,
`PhyslibExtTest.Chemistry.MacroscopicDeviationTimeAverage.projection`,
`PhyslibExtTest.Chemistry.MacroscopicDeviationTimeAverage.initialState`,
`PhyslibExtTest.Chemistry.MacroscopicDeviationTimeAverage.energyBasis`,
`PhyslibExtTest.Chemistry.MacroscopicDeviationTimeAverage.hamiltonian_hermitian`,
`PhyslibExtTest.Chemistry.MacroscopicDeviationTimeAverage.eigenvectors`,
`PhyslibExtTest.Chemistry.MacroscopicDeviationTimeAverage.no_resonances`,
`PhyslibExtTest.Chemistry.MacroscopicDeviationTimeAverage.projection_idempotent`,
`PhyslibExtTest.Chemistry.MacroscopicDeviationTimeAverage.projection_hermitian`,
`PhyslibExtTest.Chemistry.MacroscopicDeviationTimeAverage.projection_rank`,
`PhyslibExtTest.Chemistry.MacroscopicDeviationTimeAverage.initialState_normalized`,
`PhyslibExtTest.Chemistry.MacroscopicDeviationTimeAverage.basis_coefficient`,
`PhyslibExtTest.Chemistry.MacroscopicDeviationTimeAverage.projection_coefficient`,
`PhyslibExtTest.Chemistry.MacroscopicDeviationTimeAverage.mean_coefficient`,
`PhyslibExtTest.Chemistry.MacroscopicDeviationTimeAverage.deviation_coefficient`, and
`PhyslibExtTest.Chemistry.MacroscopicDeviationTimeAverage.supremum_coefficient`.

Sources: J. von Neumann, *Beweis des Ergodensatzes und des H-Theorems in der neuen Mechanik*,
Zeitschrift für Physik 57 (1929), 30–70 (English translation by R. Tumulka, The European Physical
Journal H 35 (2010), 201–237), Section 2.3, equations (72)–(78), with the bound at (79)–(82),
in the numbering of the translation, arXiv:1003.2133v2; S. Goldstein, J. L. Lebowitz,
R. Tumulka and N. Zanghì, *Long-time behavior of macroscopic quantum systems*, The European
Physical Journal H 35 (2010), 173–200, equations (15)–(20).
-/

public section

open Filter Topology Matrix
namespace PhyslibExtTest.Chemistry.MacroscopicDeviationTimeAverage
private noncomputable def energy : Fin 2 → ℝ := ![0, 1]
private noncomputable def hamiltonian : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun α => (energy α : ℂ)
private noncomputable def projection : Matrix (Fin 2) (Fin 2) ℂ := fun _ _ => 1 / 2
private noncomputable def initialState : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![3 / 5, 4 / 5]
private noncomputable def energyBasis := EuclideanSpace.basisFun (Fin 2) ℂ
private theorem hamiltonian_hermitian : hamiltonian.IsHermitian := by
  ext α β
  fin_cases α <;> fin_cases β <;>
    norm_num [hamiltonian, energy, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
private theorem eigenvectors (α : Fin 2) :
    hamiltonian *ᵥ (energyBasis α).ofLp = (energy α : ℂ) • (energyBasis α).ofLp := by
  ext i
  fin_cases α <;> fin_cases i <;>
    norm_num [hamiltonian, energyBasis, energy, EuclideanSpace.basisFun_apply,
      EuclideanSpace.single, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
      Fin.sum_univ_two, Pi.single_apply]
private theorem no_resonances (α β γ δ : Fin 2)
    (h : energy α - energy β = energy γ - energy δ) :
    (α = γ ∧ β = δ) ∨ (α = β ∧ γ = δ) := by
  fin_cases α <;> fin_cases β <;> fin_cases γ <;> fin_cases δ <;> norm_num [energy] at *
private theorem projection_idempotent : projection * projection = projection := by
  ext α β
  norm_num [projection, Matrix.mul_apply, Fin.sum_univ_two]
private theorem projection_hermitian : projection.IsHermitian := by
  ext α β
  norm_num [projection, Matrix.conjTranspose_apply]
private theorem projection_rank : projection.rank = 1 := by
  have hupper : projection.rank ≤ 1 := by
    simpa only [Matrix.vecMulVec, mul_one, projection] using!
      Matrix.rank_vecMulVec_le (fun _ : Fin 2 => (1 / 2 : ℂ)) (fun _ : Fin 2 => (1 : ℂ))
  let A := projection.submatrix (fun _ : Unit => (0 : Fin 2)) (fun _ : Unit => (0 : Fin 2))
  have hA : A.det ≠ 0 := by norm_num [A, Matrix.det_unique, projection, Matrix.submatrix]
  have hr : A.rank = 1 := by simpa using Matrix.rank_of_det_ne_zero hA
  have hl := Matrix.rank_submatrix_le projection (fun _ : Unit => (0 : Fin 2))
    (fun _ : Unit => (0 : Fin 2))
  apply le_antisymm hupper
  simpa only [← hr, A] using! hl
private theorem initialState_normalized : Quantum.FiniteState.IsNormalized initialState := by
  have hs : ‖initialState‖ ^ 2 = 1 := by
    norm_num [EuclideanSpace.norm_sq_eq, initialState, Fin.sum_univ_two,
      Complex.norm_real, Real.norm_eq_abs]
  change ‖initialState‖ = 1
  nlinarith [norm_nonneg initialState]
private theorem basis_coefficient (α : Fin 2) :
    inner ℂ (energyBasis α) initialState = ![(3 / 5 : ℂ), 4 / 5] α := by
  simpa only [energyBasis, initialState, WithLp.ofLp_toLp] using
    EuclideanSpace.basisFun_inner (Fin 2) ℂ initialState α
private theorem projection_coefficient (α β : Fin 2) :
    inner ℂ (energyBasis α) (WithLp.toLp 2 (projection *ᵥ (energyBasis β).ofLp)) = (1 / 2 : ℂ) := by
  change inner ℂ ((EuclideanSpace.basisFun (Fin 2) ℂ) α) _ = _
  rw [EuclideanSpace.basisFun_inner]
  fin_cases α <;> fin_cases β <;>
    norm_num [projection, energyBasis, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      EuclideanSpace.basisFun_apply, EuclideanSpace.single, Pi.single_apply]
private theorem mean_coefficient :
    (∑ α, ‖inner ℂ (energyBasis α) initialState‖ ^ 2 *
      (inner ℂ (energyBasis α) (WithLp.toLp 2 (projection *ᵥ (energyBasis α).ofLp))).re) =
        (1 / 2 : ℝ) := by
  norm_num [basis_coefficient, projection_coefficient, Fin.sum_univ_two,
    Complex.norm_real, Real.norm_eq_abs]
private theorem deviation_coefficient :
    (∑ α, ‖inner ℂ (energyBasis α) initialState‖ ^ 2 *
      ((inner ℂ (energyBasis α) (WithLp.toLp 2 (projection *ᵥ (energyBasis α).ofLp))).re -
        1 / 2)) ^ 2 +
        ∑ α, ∑ β with β ≠ α,
          ‖inner ℂ (energyBasis α) initialState‖ ^ 2 * ‖inner ℂ (energyBasis β) initialState‖ ^ 2 *
            ‖inner ℂ (energyBasis α) (WithLp.toLp 2 (projection *ᵥ (energyBasis β).ofLp))‖ ^ 2 =
      (72 / 625 : ℝ) := by
  norm_num [basis_coefficient, projection_coefficient, Fin.sum_univ_two, Finset.sum_filter,
    Complex.norm_real, Real.norm_eq_abs]
private theorem supremum_coefficient :
    (⨆ p : {p : Fin 2 × Fin 2 // p.1 ≠ p.2},
      ‖inner ℂ (energyBasis p.1.1) (WithLp.toLp 2 (projection *ᵥ (energyBasis p.1.2).ofLp))‖ ^ 2) +
        (⨆ α : Fin 2,
          ((inner ℂ (energyBasis α) (WithLp.toLp 2 (projection *ᵥ (energyBasis α).ofLp))).re -
            1 / 2) ^ 2) = (1 / 4 : ℝ) := by
  let : Nonempty {p : Fin 2 × Fin 2 // p.1 ≠ p.2} := ⟨⟨(0, 1), by decide⟩⟩
  norm_num [projection_coefficient, Complex.norm_real, Real.norm_eq_abs]
/-- `PhyslibExtTest.Chemistry.MacroscopicDeviationTimeAverage.two_level_time_averages` checks
both averages and the bound for a normalized superposition with a non-diagonal projection. -/
public theorem two_level_time_averages :
    let H : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal fun α => ((![0, 1] : Fin 2 → ℝ) α : ℂ)
    let P : Matrix (Fin 2) (Fin 2) ℂ := fun _ _ => 1 / 2
    let x : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![3 / 5, 4 / 5]
    let b := EuclideanSpace.basisFun (Fin 2) ℂ
    let c : Fin 2 → ℂ := fun α => inner ℂ (b α) x
    let Pm : Fin 2 → Fin 2 → ℂ := fun α β =>
      inner ℂ (b α) (WithLp.toLp 2 (P *ᵥ (b β).ofLp))
    let weight : ℝ → ℝ := fun t =>
      ‖WithLp.toLp 2 (P *ᵥ (NormedSpace.exp (-t • (Complex.I • H)) *ᵥ x.ofLp))‖ ^ 2
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, weight t) atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, (weight t - 1 / 2) ^ 2)
        atTop (𝓝 (72 / 625)) ∧
      (∑ α, ‖c α‖ ^ 2 * ((Pm α α).re - 1 / 2)) ^ 2 +
        ∑ α, ∑ β with β ≠ α, ‖c α‖ ^ 2 * ‖c β‖ ^ 2 * ‖Pm α β‖ ^ 2 ≤
          (⨆ p : {p : Fin 2 × Fin 2 // p.1 ≠ p.2}, ‖Pm p.1.1 p.1.2‖ ^ 2) +
            ⨆ α : Fin 2, ((Pm α α).re - 1 / 2) ^ 2 := by
  have h := PhyslibExt.Physics.timeAverage_macroscopicDeviation_of_noResonances (by decide)
    hamiltonian hamiltonian_hermitian energyBasis energy eigenvectors no_resonances
    projection projection_idempotent projection_hermitian projection_rank initialState
    initialState_normalized
  dsimp only at h
  refine ⟨?_, ?_, ?_⟩
  · simpa only [mean_coefficient] using! h.1
  · simpa only [deviation_coefficient, Nat.cast_one, Nat.cast_ofNat] using! h.2.1
  · simpa only [Nat.cast_one, Nat.cast_ofNat] using! h.2.2
/-- `PhyslibExtTest.Chemistry.MacroscopicDeviationTimeAverage.one_level_time_averages` checks
both averages and the empty off-diagonal supremum in one dimension. -/
public theorem one_level_time_averages :
    let H : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal fun _ => 7
    let b := EuclideanSpace.basisFun (Fin 1) ℂ
    let P : Matrix (Fin 1) (Fin 1) ℂ := 1
    let c : Fin 1 → ℂ := fun α => inner ℂ (b α) (b 0)
    let Pm : Fin 1 → Fin 1 → ℂ := fun α β =>
      inner ℂ (b α) (WithLp.toLp 2 (P *ᵥ (b β).ofLp))
    let w : ℝ → ℝ := fun t =>
      ‖WithLp.toLp 2 (NormedSpace.exp (-t • (Complex.I • H)) *ᵥ (b 0).ofLp)‖ ^ 2
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, w t) atTop (𝓝 1) ∧
      Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, (w t - 1) ^ 2) atTop (𝓝 0) ∧
      (∑ α, ‖c α‖ ^ 2 * ((Pm α α).re - 1)) ^ 2 +
        ∑ α, ∑ β with β ≠ α, ‖c α‖ ^ 2 * ‖c β‖ ^ 2 * ‖Pm α β‖ ^ 2 ≤
          (⨆ p : {p : Fin 1 × Fin 1 // p.1 ≠ p.2}, ‖Pm p.1.1 p.1.2‖ ^ 2) +
            ⨆ α : Fin 1, ((Pm α α).re - 1) ^ 2 := by
  let H : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal fun _ => 7
  let b := EuclideanSpace.basisFun (Fin 1) ℂ
  have hH : H.IsHermitian := by
    ext α β
    fin_cases α
    fin_cases β
    norm_num [H, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  have he (α : Fin 1) : H *ᵥ (b α).ofLp = (7 : ℂ) • (b α).ofLp := by
    ext i
    fin_cases α
    fin_cases i
    norm_num [H, b, EuclideanSpace.basisFun_apply, EuclideanSpace.single,
        Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.diagonal_apply, Fin.sum_univ_one]
  have hr (α β γ δ : Fin 1) (_h : (7 : ℝ) - 7 = 7 - 7) :
      (α = γ ∧ β = δ) ∨ (α = β ∧ γ = δ) := by
    exact Or.inr ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have hn : Quantum.FiniteState.IsNormalized (b 0) := b.norm_eq_one 0
  let : IsEmpty {p : Fin 1 × Fin 1 // p.1 ≠ p.2} :=
    ⟨fun p => p.2 (Subsingleton.elim _ _)⟩
  have h := PhyslibExt.Physics.timeAverage_macroscopicDeviation_of_noResonances (d := 1) (by decide)
    H hH b (fun _ => 7) he hr (1 : Matrix (Fin 1) (Fin 1) ℂ) (by simp)
    Matrix.isHermitian_one (by simp) (b 0) hn
  dsimp only at h
  have hc (α β : Fin 1) : inner ℂ (b α) (b β) = 1 := by
    rw [b.inner_eq_ite, ite_eq_left (Subsingleton.elim _ _)]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Matrix.one_mulVec, WithLp.toLp_ofLp, hc, norm_one, one_pow, Complex.one_re,
      Nat.cast_one, div_self (one_ne_zero : (1 : ℝ) ≠ 0), sub_self, Fin.sum_univ_one,
      Finset.sum_filter, ite_eq_right (not_not_intro (rfl : (0 : Fin 1) = 0)), zero_mul, mul_zero,
      add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_one] using! h.1
  · simpa only [Matrix.one_mulVec, WithLp.toLp_ofLp, hc, norm_one, one_pow, Complex.one_re,
      Nat.cast_one, div_self (one_ne_zero : (1 : ℝ) ≠ 0), sub_self, Fin.sum_univ_one,
      Finset.sum_filter, ite_eq_right (not_not_intro (rfl : (0 : Fin 1) = 0)), zero_mul, mul_zero,
      add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_one] using! h.2.1
  · simpa only [Nat.cast_one, div_self (one_ne_zero : (1 : ℝ) ≠ 0), Real.iSup_of_isEmpty]
      using! h.2.2
end PhyslibExtTest.Chemistry.MacroscopicDeviationTimeAverage
