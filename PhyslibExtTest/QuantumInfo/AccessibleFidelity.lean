/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.AccessibleFidelity

noncomputable section
open Matrix Ensemble PhyslibExt.QuantumInfo.AccessibleFidelity
open scoped Matrix ComplexOrder InnerProductSpace
namespace PhyslibExtTest.QuantumInfo.AccessibleFidelity

/-- North pole and three equally spaced rays on the opposite latitude. -/
private def amp : Fin 4 → Fin 2 → ℂ :=
  let a : ℂ := Real.sqrt 3 / 3
  let b : ℂ := Real.sqrt 6 / 3
  let u : ℂ := (-1 + Real.sqrt 3 * Complex.I) / 2
  ![![1, 0], ![a, b], ![a, b * u], ![a, b * star u]]
private lemma roots : (Real.sqrt 3) ^ 2 = 3 ∧ (Real.sqrt 6) ^ 2 = 6 :=
  ⟨Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)⟩
private lemma amp_norm (i : Fin 4) : ∑ j, ‖amp i j‖ ^ 2 = 1 := by
  rw [Fin.sum_univ_two]; simp_rw [← Complex.normSq_eq_norm_sq]
  fin_cases i <;>
    norm_num [amp, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, RCLike.star_def] <;>
    ring_nf <;> nlinarith [roots.1, roots.2, congrArg (fun x : ℝ ↦ x * (Real.sqrt 6) ^ 2) roots.1]
/-- An equiprobable complex tetrahedral ensemble. -/
private def tetra : PEnsemble (Fin 2) (Fin 4) :=
  ⟨fun i ↦ ⟨amp i, amp_norm i⟩, ProbDistribution.uniform⟩
private lemma tetra_prior (i : Fin 4) :
    (tetra.distr i : ℝ) = 1 / (Fintype.card (Fin 2) : ℝ) ^ 2 := by
  norm_num [tetra, ProbDistribution.uniform_def]
private lemma tetra_overlap (i j : Fin 4) (ne : i ≠ j) :
    ‖∑ a, star (tetra.states i a) * tetra.states j a‖ ^ 2 =
      1 / ((Fintype.card (Fin 2) : ℝ) + 1) := by
  have h3 : Real.sqrt 3 ^ 4 = 9 := by
    calc _ = (Real.sqrt 3 ^ 2) ^ 2 := by ring
         _ = _ := by rw [roots.1]; norm_num
  have h6 : Real.sqrt 6 ^ 4 = 36 := by
    calc _ = (Real.sqrt 6 ^ 2) ^ 2 := by ring
         _ = _ := by rw [roots.2]; norm_num
  change ‖∑ a, star (amp i a) * amp j a‖ ^ 2 = _; rw [← Complex.normSq_eq_norm_sq, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> try exact (ne rfl).elim
  all_goals norm_num [amp, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, RCLike.star_def]
  all_goals ring_nf
  all_goals norm_num [h3, h6, Real.sq_sqrt]

/-- Three outcomes on a qubit: the first two share a ray but have unequal weights. -/
private def ray : Fin 3 → Ket (Fin 2) := ![Ket.basis 0, Ket.basis 0, Ket.basis 1]
/-- Weights of the split computational measurement. -/
private def weight : Fin 3 → ℝ := ![1 / 3, 2 / 3, 1]
/-- A nonsymmetric measurement with three rank-one effects. -/
private def splitPOVM : POVM (Fin 3) (Fin 2) where
  mats j := weight j • (MState.pure (ray j)).M
  nonneg j := smul_nonneg (by fin_cases j <;> norm_num [weight]) (MState.pure (ray j)).nonneg
  normalized := by
    apply HermitianMat.ext; rw [HermitianMat.mat_finset_sum, Fin.sum_univ_three]; ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [weight, ray, HermitianMat.mat_smul, MState.mat_M,
        MState.pure_apply, Ket.basis, Ket.apply, Complex.real_smul]

-- All twelve distinct ordered overlaps have squared modulus one third. The reconstruction
-- rays need not be signal rays: this asymmetric three-outcome POVM attains the optimum.
example : accessibleFidelity tetra = 2 / 3 ∧
    meanFidelity tetra splitPOVM (fun j ↦ MState.pure (ray j)) = 2 / 3 := by
  obtain ⟨h, hit⟩ := sic_equality tetra tetra_prior tetra_overlap
  constructor
  · exact h.trans (by norm_num)
  · exact (hit (Fin 3) splitPOVM ray weight (fun _ ↦ rfl)).trans (by norm_num)

-- No design assumption on the input or on dimension six.
example {ι : Type} [Fintype ι] (e : PEnsemble (Fin 6) ι) : 2 / 7 ≤ accessibleFidelity e := by
  convert universal_lower_bound e using 1; norm_num

end PhyslibExtTest.QuantumInfo.AccessibleFidelity
