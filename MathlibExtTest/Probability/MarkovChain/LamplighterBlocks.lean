/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.LamplighterBlocks
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic

/-! # Lamplighter block checks -/

noncomputable section
open Matrix Polynomial Finset MathlibExt.Probability.Lamplighter
namespace MathlibExtTest.LamplighterBlocks

-- A nonuniform two-site chain. Holding refreshes only one distinct lamp; moving
-- refreshes both. The two probabilities are P(0,0)/2 and P(0,1)/4 respectively.
private def P : Matrix (Fin 2) (Fin 2) ℝ := !![2 / 3, 1 / 3;1 / 4, 3 / 4]
example : transition P (0, ∅) (0, {0}) = 1 / 3 ∧ transition P (0, ∅) (1, {0}) = 1 / 12 ∧
    transition P (0, ∅) (0, {1}) = 0 := by
  norm_num [transition, setLamp, Fintype.sum_prod_type, Fintype.sum_bool, P]

-- Killing the departure endpoint really matters: this row is zero, even though
-- arrival at 1 alone would be allowed. The surviving diagonal entry is 3/4.
example : killed P {0} 0 1 = 0 ∧ killed P {0} 1 1 = 3 / 4 := by norm_num [killed, P]

-- A genuine Walsh mode of the nonuniform chain. It is zero on position 0 and
-- changes sign with lamp 0 at position 1. Killing only on arrival would not lift
-- this particular vector, since a jump out of 0 would create a nonzero entry.
example : let h : Fin 2 → ℝ := ![0, 1]
    let f := fun z : Fin 2 × Finset (Fin 2) ↦ h z.1 * BooleanCube.fourierChar {0} z.2
    transition P *ᵥ f = (3 / 4 : ℝ) • f ∧ f ≠ 0 := by
  intro h f; apply lift_eigenfunction
  · funext x; fin_cases x <;> norm_num [mulVec, dotProduct, killed, P, h, Fin.sum_univ_succ]
  · intro z; have bad := congrFun z 1; norm_num [h] at bad

-- Both singleton blocks matter and differ. The empty block supplies eigenvalues
-- 1 and 5/12, the singleton blocks 3/4 and 2/3, and there are four zero modes.
private lemma subs : (univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, univ} := by decide +kernel
example (z : ℝ) : (transition P).charpoly.eval z =
    z ^ 4 * (z - 1) * (z - 5 / 12) * (z - 3 / 4) * (z - 2 / 3) := by
  rw [charpoly_blocks, Polynomial.eval_prod, subs]
  simp (disch := decide) only [prod_insert, prod_singleton]
  norm_num [Matrix.charpoly_fin_two, Matrix.trace, Matrix.det_fin_two,
    Fin.sum_univ_succ, killed, P, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_pow]
  ring

-- Complete uniform jumps on three sites, with holding. Degree 24: seven positive
-- eigenvalues counted with multiplicity and *seventeen*, not sixteen, zero modes.
example : (transition (.of fun _ _ : Fin 3 ↦ (3 : ℝ)⁻¹)).charpoly =
    X ^ 17 * (X - 1) * (X - C (2 / 3 : ℝ)) ^ 3 * (X - C (1 / 3 : ℝ)) ^ 3 := by
  have h := uniform_charpoly (Fin 3); norm_num [prod_range_succ, Nat.choose] at h
  rw [← one_div (3 : ℝ), h]; ring

-- A directed three-cycle has no reversible positive law. After two steps all three
-- lamps have been refreshed, but the ending position is still deterministic.
private def cycle : Matrix (Fin 3) (Fin 3) ℝ := .of fun x y ↦ if y = x + 1 then 1 else 0
private lemma k2 (S : Finset (Fin 3)) : (killed cycle S ^ 2) 0 2 = if S = ∅ then 1 else 0 := by
  have eq : (0 ∉ S ∧ 1 ∉ S ∧ 2 ∉ S) ↔ S = ∅ := by
    rw [eq_empty_iff_forall_notMem]; constructor
    · rintro ⟨a, b, c⟩ i; fin_cases i <;> assumption
    · intro h; exact ⟨h 0, h 1, h 2⟩
  by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
    by_cases h2 : (2 : Fin 3) ∈ S <;>
      norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_succ, killed, cycle, ← eq, h0, h1, h2]
example (T U : Finset (Fin 3)) : (transition cycle ^ 2) (0, T) (2, U) = 1 / 8 := by
  rw [transition_power]; simp [k2, mul_ite, BooleanCube.fourierChar]; norm_num

-- The Walsh identity is algebraic. Without a stochastic base the entries need not
-- be probabilities; on one site an entry of −2 gives weight −1 to either final lamp.
example : transition (.of fun _ _ : Fin 1 ↦ (-2 : ℝ)) (0, ∅) (0, ∅) = -1 := by
  norm_num [transition, setLamp, Fintype.sum_prod_type, Fintype.sum_bool]

-- The principal block need not be diagonalizable: after killing 0, the arc 1 → 2
-- survives, but there is no surviving path of length two. Thus characteristic-polynomial
-- multiplicities must not be interpreted as eigenspace dimensions in general.
example : killed cycle {0} ≠ 0 ∧ killed cycle {0} ^ 2 = 0 := by
  constructor
  · intro eqn
    have h := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A 1 2) eqn
    norm_num [killed, cycle] at h
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_succ, killed, cycle]

end MathlibExtTest.LamplighterBlocks
