/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biophysics.TightlyCoupledPeriodicMotor

/-!
# Tests for tightly coupled periodic stepping motors

Unequal state rates with step length two, chemical free energy three and inverse temperature one
obey local detailed balance. Period three exercises the stationary law and drift below, at and
above stall. Period two checks both coincident jump destinations. Period one exercises diffusivity,
strict randomness and efficiency bounds at a positive sub-stall load.

Sources: B. Derrida, "Velocity and diffusion constant of a periodic one-dimensional
hopping model", Journal of Statistical Physics 31 (1983), 433–450, Sec. 2,
https://doi.org/10.1007/BF01019492; M. E. Fisher and A. B. Kolomeisky, "The force
exerted by a molecular motor", PNAS 96 (1999), 6597–6602, Eqs. (1)–(9), (16)–(19),
(A1)–(A2), https://doi.org/10.1073/pnas.96.12.6597.
-/

public section

namespace DomainsTest.Biology.TightlyCoupledPeriodicMotor

open WantedExt.Biology.TightlyCoupledPeriodicMotorWanted
open scoped BigOperators

private def backward (N : ℕ) (_ : ℝ) (j : Fin N) : ℝ := (j : ℕ) + 1

private noncomputable def forward (N : ℕ) (F : ℝ) (j : Fin N) : ℝ :=
  backward N F j * Real.exp ((3 - F * 2) / (N : ℝ))

private lemma backward_pos (N : ℕ) (F : ℝ) (j : Fin N) : 0 < backward N F j := by
  unfold backward
  positivity

private lemma forward_pos (N : ℕ) (F : ℝ) (j : Fin N) : 0 < forward N F j :=
  mul_pos (backward_pos N F j) (Real.exp_pos _)

private lemma cycle_balance (N : ℕ) [NeZero N] (F : ℝ) :
    (∏ j, forward N F j / backward N F j) = Real.exp (1 * (3 - F * 2)) := by
  have hratio (j) : forward N F j / backward N F j =
      Real.exp ((3 - F * 2) / (N : ℝ)) := by
    unfold forward
    field_simp [(backward_pos N F j).ne']
  simp_rw [hratio]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  congr 1
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp

example : ∃ p : Fin 3 → ℝ, IsStationary (forward 3 1) (backward 3 1) p ∧
    p 0 = resistance (forward 3 1) (backward 3 1) 0 /
      resistancePartition (forward 3 1) (backward 3 1) ∧
    0 < resistancePartition (forward 3 1) (backward 3 1) ∧
    motorVelocity 2 (forward 3 1) (backward 3 1) p =
      2 * (1 - Real.exp (-1)) / (∑ j, resistance (forward 3 1) (backward 3 1) j) ∧
    0 < motorVelocity 2 (forward 3 1) (backward 3 1) p := by
  have h := tightly_coupled_periodic_motor 3 2 3 1 (by norm_num) (by norm_num) (by norm_num)
    (forward 3) (backward 3) (forward_pos 3) (backward_pos 3) (cycle_balance 3)
  obtain ⟨p, hp⟩ := h.1 1
  obtain ⟨_, hZ, hprob, hR, hv, hpos, _, _⟩ := h.2.1 1 p hp
  refine ⟨p, hp, hprob 0, ?_, ?_, hpos.mpr (by norm_num)⟩
  · rwa [hZ]
  · norm_num at hv
    exact hv

example : ∃ p : Fin 3 → ℝ, IsStationary (forward 3 (3 / 2)) (backward 3 (3 / 2)) p ∧
    motorVelocity 2 (forward 3 (3 / 2)) (backward 3 (3 / 2)) p = 0 := by
  have h := tightly_coupled_periodic_motor 3 2 3 1 (by norm_num) (by norm_num) (by norm_num)
    (forward 3) (backward 3) (forward_pos 3) (backward_pos 3) (cycle_balance 3)
  obtain ⟨p, hp⟩ := h.1 (3 / 2)
  exact ⟨p, hp, h.2.2.1 p hp⟩

example : ∃ p : Fin 3 → ℝ, IsStationary (forward 3 2) (backward 3 2) p ∧
    motorVelocity 2 (forward 3 2) (backward 3 2) p < 0 := by
  have h := tightly_coupled_periodic_motor 3 2 3 1 (by norm_num) (by norm_num) (by norm_num)
    (forward 3) (backward 3) (forward_pos 3) (backward_pos 3) (cycle_balance 3)
  obtain ⟨p, hp⟩ := h.1 2
  obtain ⟨_, _, _, _, _, _, _, hneg⟩ := h.2.1 2 p hp
  exact ⟨p, hp, hneg.mpr (by norm_num)⟩

example : ∃ p : Fin 2 → ℝ, IsStationary (forward 2 1) (backward 2 1) p ∧
    p 0 * forward 2 1 0 + p 0 * backward 2 1 0 =
      p 1 * (forward 2 1 1 + backward 2 1 1) ∧
    0 < motorVelocity 2 (forward 2 1) (backward 2 1) p := by
  have h := tightly_coupled_periodic_motor 2 2 3 1 (by norm_num) (by norm_num) (by norm_num)
    (forward 2) (backward 2) (forward_pos 2) (backward_pos 2) (cycle_balance 2)
  obtain ⟨p, hp⟩ := h.1 1
  obtain ⟨_, _, _, _, _, hpos, _, _⟩ := h.2.1 1 p hp
  exact ⟨p, hp, by simpa using hp.2.2 1, hpos.mpr (by norm_num)⟩

example : ∃ p : Fin 1 → ℝ, IsStationary (forward 1 1) (backward 1 1) p ∧
    motorVelocity 2 (forward 1 1) (backward 1 1) p =
      2 * (forward 1 1 0 - backward 1 1 0) ∧
    singleStateDiffusivity 2 (forward 1 1 0) (backward 1 1 0) =
      2 * (forward 1 1 0 + backward 1 1 0) ∧
    2 * singleStateDiffusivity 2 (forward 1 1 0) (backward 1 1 0) /
        (2 * motorVelocity 2 (forward 1 1) (backward 1 1) p) =
      Real.cosh (1 / 2) / Real.sinh (1 / 2) ∧
    1 < 2 * singleStateDiffusivity 2 (forward 1 1 0) (backward 1 1 0) /
      (2 * motorVelocity 2 (forward 1 1) (backward 1 1) p) ∧
    motorVelocity 2 (forward 1 1) (backward 1 1) p /
      (3 * motorVelocity 2 (forward 1 1) (backward 1 1) p / 2) = 2 / 3 ∧
    (1 : ℝ) * 2 / 3 < 1 := by
  have h := tightly_coupled_periodic_motor 1 2 3 1 (by norm_num) (by norm_num) (by norm_num)
    (forward 1) (backward 1) (forward_pos 1) (backward_pos 1) (cycle_balance 1)
  obtain ⟨p, hp⟩ := h.1 1
  obtain ⟨hv, hD, hrandom, heff⟩ := h.2.2.2 rfl 1 p hp
  obtain ⟨hratio, hbound⟩ := hrandom (by norm_num)
  obtain ⟨hη, hlt⟩ := heff (by norm_num) (by norm_num)
  refine ⟨p, hp, hv, ?_, ?_, hbound, ?_, hlt⟩
  · norm_num at hD
    exact hD
  · norm_num at hratio
    exact hratio
  · simpa using hη

end DomainsTest.Biology.TightlyCoupledPeriodicMotor
