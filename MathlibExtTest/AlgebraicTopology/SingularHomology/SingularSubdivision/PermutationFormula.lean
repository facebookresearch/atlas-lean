/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.SingularHomology.SingularSubdivision.PermutationFormula
import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Tactic

/-! Check the sign on an oriented edge and the parametrizations on the triangle. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology SubdivisionFlag
open scoped Simplicial
namespace SubdivisionFlagTest

variable {C : Type*} [Category C] [Preadditive C] [HasCoproducts.{0} C] (R : C)

-- The negative term is the path *from the midpoint to the initial endpoint*.
example (a b : ℝ) :
    (linSSet ℝ).ιChainComplex (R := R) ![a, b] ≫ subdivision R ℝ 1 =
      (linSSet ℝ).ιChainComplex (R := R) ![(a + b) / 2, b] -
      (linSSet ℝ).ιChainComplex (R := R) ![(a + b) / 2, a] := by
  have perms : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have v (p : Equiv.Perm (Fin 2)) : vertices ![a, b] p = ![(a + b) / 2, ![a, b] (p 1)] := by
    funext i; fin_cases i
    · change vertices ![a, b] p 0 = (a + b) / 2
      rw [vertices_zero, linSimplexBarycenter_eq_avg, Fin.sum_univ_two]; simp; ring
    · exact vertices_last ![a, b] p
  rw [linear, perms, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1)]
  simp only [v, map_one, Units.val_one, one_smul,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), Units.val_neg, neg_smul,
    Equiv.Perm.one_apply, Equiv.swap_apply_right, sub_eq_add_neg]; rfl

-- At new-flag vertex one, removing vertex two first leaves the midpoint of 0 and 1.
example : let p : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    let u := parameter p (Convexity.StdSimplex.single 1)
    u.weights 0 = 1 / 2 ∧ u.weights 1 = 1 / 2 ∧ u.weights 2 = 0 := by
  intro p u
  simp only [u, parameter_vertex]; norm_num [p, Equiv.swap_apply_def]

-- The formula also checks an interior parameter. For removal order 0,1,2, one
-- third of the mass at each of the three flag vertices gives (1/9,5/18,11/18).
example : let a := Convexity.StdSimplex.ofWeights (fun _ : Fin 3 ↦ (1 / 3 : ℝ))
                       (fun _ ↦ by norm_num) (by norm_num)
    let u := parameter (Equiv.refl (Fin 3)) a
    u.weights 0 = 1 / 9 ∧ u.weights 1 = 5 / 18 ∧ u.weights 2 = 11 / 18 := by
  intro a u
  simp only [u, parameter_weights, a, Convexity.StdSimplex.ofWeights_weights]
  norm_num [Fin.sum_univ_succ, Fin.le_def, Fin.val_succ]

-- A nonlinear simplex in ℝ is fixed by swapping the first two input coordinates.
-- Its subdivision cancels in ordinary chains, without choosing any orientation quotient.
private def quadratic : C(Convexity.StdSimplex ℝ (Fin 3), ℝ) :=
  ⟨fun a ↦ a.weights 0 * a.weights 1,
    (Convexity.StdSimplex.continuous_weights_apply (R := ℝ) 0).mul
      (Convexity.StdSimplex.continuous_weights_apply (R := ℝ) 1)⟩

example : let X := TopCat.of ℝ
    let σ := (X.toSSetObjEquiv (Opposite.op ⦋2⦌)).symm quadratic
    (TopCat.toSSet.obj X).ιChainComplex (R := R) σ ≫ (genericSingSubdivHomULift R X).f 2 = 0 := by
  intro X σ; apply swap_cancel R X σ (by decide : (0 : Fin 3) ≠ 1); intro a
  simp only [σ, Equiv.apply_symm_apply]; change _ * _ = a.weights 0 * a.weights 1
  simp [Convexity.StdSimplex.weights_map, Finsupp.mapDomain_equiv_apply, mul_comm]

end SubdivisionFlagTest
