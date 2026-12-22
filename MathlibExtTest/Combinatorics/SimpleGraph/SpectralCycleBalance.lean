/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.SpectralCycleBalance
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

open Matrix Polynomial SimpleGraph SimpleGraph.SpectralBalance

-- Every edge is negative. Length three detects the triangle, whereas length four is blind.
private abbrev G : SimpleGraph (Fin 3) := ⊤
private def W : Matrix (Fin 3) (Fin 3) ℤ := !![0, 2, 5; 2, 0, 3; 5, 3, 0]
private noncomputable abbrev liftW := (Int.castRingHom ℝ).mapMatrix W
private lemma weights :
    Represents G (fun _ => true) liftW ((Int.castRingHom ℝ).mapMatrix (-W)) := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · intro i j h; fin_cases i <;> fin_cases j <;>
      first | exact (h (by decide)).elim | norm_num [liftW, W, RingHom.mapMatrix_apply]
  · intro i j h; fin_cases i <;> fin_cases j <;>
      first | exact (h (by decide)).elim | norm_num [liftW, W, RingHom.mapMatrix_apply]
  · intro i j; simp [liftW, RingHom.mapMatrix_apply]

example : (W ^ 3).trace = 180 ∧ ((-W) ^ 3).trace = -180 ∧ (W ^ 4).trace = ((-W) ^ 4).trace := by
  decide +kernel
example : check W (-W) = false ∧ check W W = true := by decide +kernel
example : ¬∃ side : Fin 3 → Bool, ∀ ⦃u v⦄, G.Adj u v → true = (side u ^^ side v) := by
  rw [← check_iff W (-W) weights]; decide +kernel
example : ∃ (i : Fin 3) (p : G.Walk i i), p.IsCycle ∧ ¬Even (p.edges.countP (fun _ => true)) ∧
    p.length ≤ 3 ∧ (((Int.castRingHom ℝ).mapMatrix (-W)) ^ p.length).trace <
      (liftW ^ p.length).trace := by
  apply (cycle_witness weights).mp; intro eq
  have ok := (check_iff W (-W) weights).mpr ((acharya weights).1.mp eq)
  exact (by decide +kernel : check W (-W) ≠ true) ok

-- The direct one-edge walks from root 0 assign both other vertices the same side.
-- Their connecting negative edge closes the explicit negative triangle certificate.
private def paths (v : Fin 3) : G.Walk 0 v :=
  if eq : v = 0 then eq ▸ .nil else .cons (show G.Adj 0 v from Ne.symm eq) .nil
example : referenceSide (fun _ => true) paths 1 = true ∧
    referenceSide (fun _ => true) paths 2 = true := by decide +kernel
example : ¬Even
    (((paths 1).append (.cons (show G.Adj 1 2 by decide) (paths 2).reverse)).edges.countP
    (fun _ => true)) := by
  apply ((reference_certificate weights paths).2 1 2 (by decide)).mp; decide +kernel

-- Switching vertex 1 changes the two incident edges, so the same comparison now accepts.
private def S : Matrix (Fin 3) (Fin 3) ℤ := !![0, -2, 5; -2, 0, -3; 5, -3, 0]
example : check W S = true := by decide +kernel

-- An all-negative triangle has −2 as an eigenvalue, but not +2. Taking absolute values
-- alone would incorrectly declare it balanced.
private noncomputable abbrev T := G.adjMatrix ℝ
private lemma eig (A : Matrix (Fin 3) (Fin 3) ℝ) (z : ℝ) : A.charpoly.IsRoot z ↔
    (diagonal (fun _ => z) - A).det = 0 := by simp [Polynomial.IsRoot, Matrix.eval_charpoly]
example : T.charpoly.IsRoot 2 ∧ (-T).charpoly.IsRoot (-2) ∧ ¬(-T).charpoly.IsRoot 2 := by
  simp only [eig]
  norm_num [T, G, Matrix.det_fin_three, Matrix.one_apply, SimpleGraph.adjMatrix_apply]

-- Connectivity is essential for testing only the top eigenvalue. An independent edge
-- with weight three dominates either signed triangle, without cancelling the trace gap.
private noncomputable abbrev E : Matrix (Fin 2) (Fin 2) ℝ := !![0, 3;3, 0]
private lemma triPoly (z : ℝ) :
    T.charpoly.eval z = (z - 2) * (z + 1) ^ 2 ∧ (-T).charpoly.eval z = (z + 2) * (z - 1) ^ 2 := by
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly]
  norm_num [T, G, SimpleGraph.adjMatrix_apply, Matrix.det_fin_three, Matrix.one_apply]
  constructor <;> ring
example : let U := fromBlocks T (0 : Matrix (Fin 3) (Fin 2) ℝ) 0 E
          let A := fromBlocks (-T) (0 : Matrix (Fin 3) (Fin 2) ℝ) 0 E
          IsGreatest {z | U.charpoly.IsRoot z} (3 : ℝ) ∧ IsGreatest {z | A.charpoly.IsRoot z} 3 ∧
          A.charpoly ≠ U.charpoly := by
  dsimp only; rw [Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_fromBlocks_zero₂₁]
  have edge (z : ℝ) : E.charpoly.eval z = (z - 3) * (z + 3) := by
    rw [Matrix.eval_charpoly]; norm_num [E, Matrix.det_fin_two, Matrix.one_apply]; ring
  have sign (z : ℝ) := triPoly z
  constructor
  · constructor
    · change ((_ * _ : ℝ[X]).eval 3) = 0; rw [eval_mul, edge]; norm_num
    · intro z hz; change ((_ * _ : ℝ[X]).eval z) = 0 at hz
      rw [eval_mul, (sign z).1, edge] at hz
      rcases mul_eq_zero.mp hz with q | q <;> rcases mul_eq_zero.mp q with q | q <;>
        simp_all <;> linarith
  constructor
  · constructor
    · change ((_ * _ : ℝ[X]).eval 3) = 0; rw [eval_mul, edge]; norm_num
    · intro z hz; change ((_ * _ : ℝ[X]).eval z) = 0 at hz
      rw [eval_mul, (sign z).2, edge] at hz
      rcases mul_eq_zero.mp hz with q | q <;> rcases mul_eq_zero.mp q with q | q <;>
        simp_all <;> linarith
  · intro same; have val := congrArg (Polynomial.eval 2) same
    rw [eval_mul, eval_mul, (sign 2).1, (sign 2).2, edge] at val; norm_num at val
