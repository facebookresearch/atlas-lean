/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MatrixGameSymmetry
import Mathlib.Tactic

/-! # Direction of pullbacks and a genuine orbit reduction of a matrix game -/

open Convexity Finset Matrix
open MathlibExt.GameTheory.MatrixGameSymmetry MathlibExt.GameTheory.ZeroSumLP
open MathlibExt.GameTheory.ZeroSumOptimal

namespace MathlibExtTest.MatrixGameSymmetry

private def matchSum : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => if i + j = 0 then 1 else 0

-- Opposite three-cycles preserve the sum of the indices. Starting at (0,0), the pullbacks
-- are concentrated at (2,1). Inverting just the column permutation would give (2,2) and lose.
example :
    let π := Equiv.addRight (1 : Fin 3)
    let σ := Equiv.addRight (2 : Fin 3)
    let p := StdSimplex.single (R := ℝ) (0 : Fin 3)
    (p.weights ∘ π) ⬝ᵥ (matchSum *ᵥ (p.weights ∘ σ)) = 1 ∧
      (p.weights ∘ π) 2 = 1 ∧ (p.weights ∘ σ) 1 = 1 ∧ matchSum 2 2 = 0 := by
  intro π σ p
  have h i j : matchSum (π i) (σ j) = matchSum i j := by
    have eq : ∀ i j : Fin 3, π i + σ j = i + j := by decide
    simp [matchSum, eq]
  rw [payoff_pullback matchSum π σ h p p]
  have e₁ : π 2 = 0 := by decide
  have e₂ : σ 1 = 0 := by decide
  norm_num [Function.comp_apply, e₁, e₂, p, Finsupp.single_eq_pi_single, matchSum,
    mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply]

-- A 3-by-3 identity payoff has one row orbit and one column orbit under simultaneous
-- permutation. Its representative entry is 1, but the actual 1-by-1 reduced game pays 1/3.
example :
    let A := (1 : Matrix (Fin 3) (Fin 3) ℝ)
    let R := MonoidHom.id (Equiv.Perm (Fin 3))
    let rep := fun _ : Fin 1 => (0 : Fin 3)
    let B := orbitMatrix A R rep rep
    matrixGameValue A = matrixGameValue B ∧ B 0 0 = 1 / 3 ∧ A 0 0 = 1 := by
  intro A R rep B
  have sym (g : Equiv.Perm (Fin 3)) (i j) : A (R g i) (R g j) = A i j := by
    simp [A, R, Matrix.one_apply]
  have cover (i : Fin 3) : ∃ g a, R g (rep a) = i :=
    ⟨Equiv.swap 0 i, 0, Equiv.swap_apply_left ..⟩
  have eq := (orbit_reduction A R R sym rep rep cover cover).1
  let u := StdSimplex.ofWeights (fun _ : Fin 3 => (1/3 : ℝ)) (fun _ => by norm_num)
    (by norm_num [Fin.sum_univ_three])
  have v := (matrixGameValue_eq_of_certificate (A := A) u u (t := 1/3)
    (fun j => by simp [A, u]) (fun i => by simp [A, u])).1
  let p := StdSimplex.single (R := ℝ) (0 : Fin 1)
  have b := (matrixGameValue_eq_of_certificate (A := B) p p (t := B 0 0)
    (fun j => by rw [Subsingleton.elim j 0]; simp [vecMul, dotProduct])
    (fun i => by rw [Subsingleton.elim i 0]; simp [mulVec, dotProduct])).1
  exact ⟨eq, b.symm.trans (eq.symm.trans v), by simp [A]⟩

-- Fixed optimal laws need not exhaust the optimal set: in a constant game a point mass
-- is optimal without being fixed by a swap.
example : let p := StdSimplex.single (R := ℝ) (0 : Fin 2)
    IsMaximinStrategy (0 : Matrix (Fin 2) (Fin 2) ℝ) p ∧
      p.weights ((Equiv.swap 0 1) 0) ≠ p.weights 0 := by
  intro p
  refine ⟨(matrixGameValue_eq_of_certificate (A := 0) p p (t := 0) (by simp) (by simp)).2.1, ?_⟩
  norm_num [p, Finsupp.single_eq_pi_single, Pi.single_apply]

end MathlibExtTest.MatrixGameSymmetry
