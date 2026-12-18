/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.StatisticalMechanics.FermiDiracModes

/-!

# Tests for the Fermi–Dirac occupation of independent modes

-/

open Chemistry.FiniteEnsembles

namespace PhyslibExtTest.StatisticalMechanics.FermiDiracModes

/-!

## A. Independent subsystems

-/

/-- Two independent two-level systems at `β = 0`: the partition function counts the `4` joint
states. -/
example : partitionFunction (fun x : Fin 2 → Fin 2 => ∑ k, twoLevelEnergy 1 (x k)) 0 = 4 := by
  rw [partitionFunction_sum_energies]
  norm_num [partitionFunction_twoLevelEnergy]

/-- Three independent subsystems: the joint probability that subsystem `0` is in state `1` is that
subsystem's own Boltzmann probability of state `1`. -/
example (e : Fin 3 → Fin 2 → ℝ) (β : ℝ) :
    ∑ x : Fin 3 → Fin 2, boltzmannProb (fun x => ∑ j, e j (x j)) β x * (if x 0 = 1 then 1 else 0) =
      boltzmannProb (e 0) β 1 := by
  rw [sum_boltzmannProb_sum_energies_mul e β 0 fun a => if a = 1 then 1 else 0]
  simp

/-- Boundary case: with no subsystems there is one joint state, of total energy `0` and Boltzmann
probability `1`, the empty product. -/
example (e : Empty → Fin 2 → ℝ) (β : ℝ) (x : Empty → Fin 2) :
    boltzmannProb (fun x : Empty → Fin 2 => ∑ k, e k (x k)) β x = 1 := by
  rw [boltzmannProb_sum_energies]
  simp

/-!

## B. Two-level system

-/

/-- The general two-level formula reproduces the worked example `boltzmannProb_twoLevelEnergy_one`:
at `β * Δ = log 3`, state `1` has probability `1 / 4`. -/
example {β Δ : ℝ} (h : β * Δ = Real.log 3) : boltzmannProb (twoLevelEnergy Δ) β 1 = 1 / 4 := by
  rw [boltzmannProb_twoLevelEnergy_one_eq_one_div, h, Real.exp_log (by norm_num)]
  norm_num

/-- At `β = 0` both states of a two-level system have probability `1 / 2`, whatever `Δ`. -/
example (Δ : ℝ) :
    boltzmannProb (twoLevelEnergy Δ) 0 0 = 1 / 2 ∧ boltzmannProb (twoLevelEnergy Δ) 0 1 = 1 / 2 := by
  rw [boltzmannProb_twoLevelEnergy_zero_eq_one_sub, boltzmannProb_twoLevelEnergy_one_eq_one_div]
  norm_num

/-!

## C. Fermi–Dirac occupation of independent modes

-/

/-- Boundary case: with no modes, the grand partition function is `1` and the mean particle number
is `0`. -/
example (ε : Empty → ℝ) {β : ℝ} (hβ : 0 < β) (μ : ℝ) :
    partitionFunction (fun n : Empty → Fin 2 =>
        ∑ k, ((n k : ℕ) : ℝ) * ε k - μ * ∑ k, ((n k : ℕ) : ℝ)) β = 1 := by
  have h := (WantedExt.Physics.fermiDirac_occupation ε hβ μ).1
  simpa using h

/-- One mode at the chemical potential is occupied with probability `1 / 2`. -/
example (μ : ℝ) {β : ℝ} (hβ : 0 < β) :
    ∑ n ∈ Finset.univ.filter (fun n : Unit → Fin 2 => n () = 1),
        boltzmannProb (fun n : Unit → Fin 2 =>
          ∑ k, ((n k : ℕ) : ℝ) * (fun _ => μ) k - μ * ∑ k, ((n k : ℕ) : ℝ)) β n = 1 / 2 := by
  have h := WantedExt.Physics.fermiDirac_occupation (fun _ : Unit => μ) hβ μ
  rw [h.2.1.2 ()]
  exact h.2.2.2.2.1

end PhyslibExtTest.StatisticalMechanics.FermiDiracModes
