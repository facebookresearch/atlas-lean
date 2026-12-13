/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.FixedDiagonalEnsemble

noncomputable section
open Matrix Ensemble PhyslibExt.QuantumInfo.FixedDiagonalEnsemble
open scoped Matrix
namespace PhyslibExtTest.QuantumInfo.FixedDiagonalEnsemble

/-- Two qutrit branches have the same populations but opposite nonreal coherences. -/
private def branch (s : Fin 2) : Ket (Fin 3) where
  vec := ![3 / 5, (if s = 0 then 1 else - 1 : ℂ) * 4 * Complex.I / 5, 0]
  normalized' := by fin_cases s <;> norm_num [Fin.sum_univ_three, norm_div, norm_mul]
/-- A nonuniform mixture (a uniform one would cancel the off-diagonal). -/
private def weights : ProbDistribution (Fin 2) := ProbDistribution.mk' ![(3 / 4 : ℝ), 1 / 4]
  (fun i ↦ by fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_two])
/-- The qutrit probe with a missing computational-basis level. -/
private abbrev probe := mix (toMEnsemble (⟨branch, weights⟩ : PEnsemble (Fin 3) (Fin 2)))
private lemma probe_matrix : probe.m =
    !![9 / 25, -6 * Complex.I / 25, 0; 6 * Complex.I / 25, 16 / 25, 0; 0, 0, 0] := by
  rw [probe, mix_of, Fin.sum_univ_two]
  change (3 / 4 : ℝ) • (MState.pure (branch 0)).m + (1 / 4 : ℝ) • (MState.pure (branch 1)).m = _
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [branch, MState.pure_apply, Ket.apply, Complex.real_smul, map_ofNat, Complex.I_sq] <;>
    ring_nf; norm_num [Complex.I_sq, map_ofNat]

-- The populations, including the zero, hold in every pure branch of the returned ensemble.
example : ∃ n, ∃ E : PEnsemble (Fin 3) (Fin n), mix (toMEnsemble E) = probe ∧
    ∀ i, (MState.pure (E.states i)).m.diag = ![9 / 25, 16 / 25, 0] := by
  obtain ⟨n, E, hm, hs⟩ := exists_ensemble_of_card_le_three probe (by decide)
  refine ⟨n, E, hm, fun i ↦ ?_⟩; funext j; change (MState.pure (E.states i)).m j j = _
  rw [hs i j, probe_matrix]; fin_cases j <;> rfl

-- The obstruction persists with a fifth basis label: its diagonal there is 1/5, not zero.
example : ∃ ρ : MState (Fin 5), ρ.m.rank = 2 ∧ (∀ j, ρ.m j j = (1 / 5 : ℂ)) ∧
    ¬ HasFixedDiagonalEnsemble ρ := by
  simpa only [Fintype.card_fin, Nat.cast_ofNat, one_div] using
    (exists_uniform_diagonal_obstruction (d := Fin 5) (by decide))

/-- A different state with the same uniform diagonal need not be obstructed. -/
private def phased : Ket (Fin 4) where
  vec := ![1 / 2, Complex.I / 2, -1 / 2, -Complex.I / 2]
  normalized' := by norm_num [Fin.sum_univ_four, norm_div]
example : (∀ j, (MState.pure phased).m j j = (1 / 4 : ℂ)) ∧
    HasFixedDiagonalEnsemble (MState.pure phased) := by
  constructor
  · intro j; fin_cases j <;>
      norm_num [phased, MState.pure_apply, Ket.apply, Complex.I_sq, map_ofNat] <;>
      ring_nf <;> norm_num [Complex.I_sq]
  · exact ⟨1, trivial_pEnsemble phased 0, trivial_pEnsemble_mix phased _, fun _ _ ↦ rfl⟩

end PhyslibExtTest.QuantumInfo.FixedDiagonalEnsemble
