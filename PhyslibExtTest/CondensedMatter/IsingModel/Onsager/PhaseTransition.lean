/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.PhaseTransition
public import PhyslibExt.CondensedMatter.IsingModel.Onsager.PeriodicSquareLatticeLimit
public import PhyslibExt.CondensedMatter.IsingModel.Onsager.CriticalNonAnalytic

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Onsager.PhaseTransition`

* The all-plus configuration has energy `-2L²` on every periodic `L × L` lattice.
* Infinite temperature, computed directly: at `β = 0` every free energy density is `log 2`, and
  `tendsto_finiteIsingFreeEnergySeq` agrees: Onsager's pressure at `0` is `log 2`.
* The limit is even in `β`.
* Non-vacuity of `ising_2d_phase_transition`: its limit clause determines `F`, which is Onsager's
  pressure at `|β|`; the proof's critical point `ons_betaC` satisfies `sinh 2β_c = 1`, and
  Onsager's pressure is not analytic there.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Onsager.PhaseTransition

open Filter
open scoped Topology
open _root_.StatMech.Onsager _root_.StatMech.Onsager.SquareLattice

/-- The all-plus configuration has energy `-2L²`. -/
lemma isingEnergy_allPlus (L : ℕ) [NeZero L] :
    isingEnergy L (fun _ => true) = -(2 * (L : ℝ) ^ 2) := by
  simp [isingEnergy, spinValue, Finset.card_univ, ZMod.card]
  ring

/-- At `β = 0` the free energy density is `log 2` on every lattice. -/
lemma finiteIsingFreeEnergy_zero (L : ℕ) [NeZero L] : finiteIsingFreeEnergy L 0 = Real.log 2 := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  simp only [finiteIsingFreeEnergy, isingPartitionFunction, neg_zero, zero_mul, Real.exp_zero,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_prod, ZMod.card]
  push_cast
  rw [Real.log_pow]
  field_simp
  push_cast
  ring

-- The limit at `β = 0` is Onsager's pressure at `0`, and the direct computation gives `log 2`.
example : ons_pressure 0 = Real.log 2 := by
  have h := tendsto_finiteIsingFreeEnergySeq 0
  have h' : Tendsto (fun n : ℕ => finiteIsingFreeEnergySeq n 0) atTop (𝓝 (Real.log 2)) := by
    refine tendsto_const_nhds.congr fun n => ?_
    exact (finiteIsingFreeEnergy_zero (n + 1)).symm
  simpa using tendsto_nhds_unique h h'

-- The limit at `-β` is the limit at `β`.
example (β : ℝ) :
    Tendsto (fun n : ℕ => finiteIsingFreeEnergySeq n (-β)) atTop (𝓝 (ons_pressure |β|)) := by
  simpa using tendsto_finiteIsingFreeEnergySeq (-β)

/-- Any function satisfying the limit clause of `ising_2d_phase_transition` is Onsager's pressure
at `|β|`. -/
lemma eq_ons_pressure_of_tendsto (F : ℝ → ℝ)
    (hF : ∀ β : ℝ, Tendsto (fun n : ℕ => finiteIsingFreeEnergySeq n β) atTop (𝓝 (F β))) :
    F = fun β => ons_pressure |β| :=
  funext fun β => tendsto_nhds_unique (hF β) (tendsto_finiteIsingFreeEnergySeq β)

-- The limit function of the phase transition theorem is Onsager's pressure at `|β|`.
example : ∃ βc : ℝ, 0 < βc ∧ ¬ AnalyticAt ℝ (fun β => ons_pressure |β|) βc := by
  obtain ⟨F, βc, hβc, hF, hna⟩ := ising_2d_phase_transition
  exact ⟨βc, hβc, eq_ons_pressure_of_tendsto F hF ▸ hna⟩

-- Onsager's pressure is not analytic at the Kramers–Wannier point `sinh 2β_c = 1`.
example : Real.sinh (2 * ons_betaC) = 1 ∧ ¬ AnalyticAt ℝ ons_pressure ons_betaC :=
  ⟨ons_betaC_sinh, ons_pressure_not_analyticAt⟩

end PhyslibExtTest.CondensedMatter.IsingModel.Onsager.PhaseTransition
