/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.SteadyStateDataConsistency
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for semidefinite relaxation for steady-state data consistency

The one-species, one-measurement instance with steady states `y = ±1` and data bounds
selecting `y = 1` exercises the lifting of a consistent steady state, recovery from a
rank-one point, strict convex combinations of two distinct feasible points, and two dual
infeasibility certificates: on the sign-flipped data with empty bounds, and on data with
nonempty bounds `1/4 ≤ y ≤ 3/4` excluding both steady states via the `λᵢ Qᵢ` and `Lᵀ S L`
terms.

Source: L. Kuepfer, U. Sauer, P. A. Parrilo, "Efficient classification of complete
parameter regions based on semidefinite programming", BMC Bioinformatics 8 (2007) 12,
Equations 1 to 8, 16 and 17 (convex relaxation) and 18 to 20 (weak duality),
https://doi.org/10.1186/1471-2105-8-12.
-/

namespace DomainsTest.Biology.SteadyStateDataConsistency

open WantedExt.Biology.SteadyStateDataConsistencyWanted
open scoped Matrix

private def Qdef : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ => !![-1, 0; 0, 1]

private def Mdef : Matrix (Fin 1) (Fin 1) ℝ := !![2]

private def bdef : Fin 1 → ℝ := ![3]

private noncomputable def epsDef : ℝ := 1 / 2

private def y1 : Fin 1 → ℝ := ![1]

private theorem one_add_one : (1 : ℕ) + 1 = 2 := rfl

private theorem hQsymm : ∀ i : Fin 1, (Qdef i).IsSymm := by
  intro i
  fin_cases i
  show (Qdef 0).transpose = Qdef 0
  ext a b
  fin_cases a <;> fin_cases b <;> rfl

private theorem hSteady : IsSteady 1 Qdef y1 := by
  intro i
  fin_cases i
  simp only [one_add_one]
  norm_num [xOf, y1, Qdef, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem hData : DataBounds 1 1 Mdef bdef epsDef y1 := by
  intro j
  fin_cases j
  norm_num [Mdef, bdef, epsDef, y1, Matrix.mulVec, dotProduct, Fin.sum_univ_one]

private theorem hFeasLift : RelaxFeasible 1 1 Qdef (measMatrix 1 1 Mdef bdef epsDef)
    (Matrix.vecMulVec (xOf 1 y1) (xOf 1 y1)) :=
  (semidefiniteRelaxation_dataConsistency 1 1 Qdef hQsymm Mdef bdef epsDef).1.2
    y1 hSteady hData

private noncomputable def X2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 99 / 101; 99 / 101, 1]

private theorem hFeas2 : RelaxFeasible 1 1 Qdef (measMatrix 1 1 Mdef bdef epsDef) X2 := by
  simp only [RelaxFeasible]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    simp only [one_add_one]
    norm_num [Qdef, X2, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  · norm_num [X2]
  · intro r
    obtain ⟨j, c⟩ := r
    fin_cases j
    cases c <;> simp only [one_add_one] <;>
      norm_num [measMatrix, e1, X2, Mdef, bdef, epsDef, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
  · intro r s
    obtain ⟨j1, c1⟩ := r
    obtain ⟨j2, c2⟩ := s
    fin_cases j1
    fin_cases j2
    cases c1 <;> cases c2 <;>
      simp only [measMatrix, X2, Mdef, bdef, epsDef, Matrix.mul_apply,
        Matrix.transpose_apply] <;>
      repeat rw [Fin.sum_univ_two]
    all_goals norm_num
  · have hX2eq : X2 = Matrix.vecMulVec ![1, 99 / 101] ![1, 99 / 101]
        + Matrix.vecMulVec ![0, 20 / 101] ![0, 20 / 101] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [X2, Matrix.add_apply, Matrix.vecMulVec_apply]
    rw [hX2eq]
    have h1 := Matrix.posSemidef_vecMulVec_self_star (![1, 99 / 101] : Fin 2 → ℝ)
    have h2 := Matrix.posSemidef_vecMulVec_self_star (![0, 20 / 101] : Fin 2 → ℝ)
    simp only [star_trivial] at h1 h2
    exact Matrix.PosSemidef.add h1 h2

private theorem hConvex : Convex ℝ {X : Matrix (Fin 2) (Fin 2) ℝ |
    RelaxFeasible 1 1 Qdef (measMatrix 1 1 Mdef bdef epsDef) X} :=
  (semidefiniteRelaxation_dataConsistency 1 1 Qdef hQsymm Mdef bdef epsDef).1.1

example : RelaxFeasible 1 1 Qdef (measMatrix 1 1 Mdef bdef epsDef)
    ((1 / 2 : ℝ) • Matrix.vecMulVec (xOf 1 y1) (xOf 1 y1) + (1 / 2 : ℝ) • X2) := by
  have h := hConvex hFeasLift hFeas2 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  exact h

example : IsSteady 1 Qdef y1 ∧ DataBounds 1 1 Mdef bdef epsDef y1 := by
  have h := (semidefiniteRelaxation_dataConsistency 1 1 Qdef hQsymm Mdef bdef
    epsDef).2.1 (xOf 1 y1) hFeasLift (Matrix.cons_val_zero 1 y1)
  have htail : (fun i : Fin 1 => (xOf 1 y1) i.succ) = y1 :=
    funext fun i => Matrix.cons_val_succ 1 y1 i
  rwa [htail] at h

private def b2 : Fin 1 → ℝ := ![-3]

private theorem hDual : DualFeasible 1 1 0 Qdef (measMatrix 1 1 Mdef b2 epsDef) 1
    (fun _ => 0) (fun _ => 1) 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [one_add_one]
    have hdiag : (0 : Matrix (Fin 2) (Fin 2) ℝ)
        - ((1 : ℝ) • Matrix.vecMulVec (e1 1) (e1 1)
          + (∑ i, (fun _ => (0 : ℝ)) i • Qdef i)
        + Matrix.vecMulVec (e1 1)
          ((Matrix.transpose (measMatrix 1 1 Mdef b2 epsDef)).mulVec (fun _ => (1 : ℝ)))
        + Matrix.vecMulVec
          ((Matrix.transpose (measMatrix 1 1 Mdef b2 epsDef)).mulVec (fun _ => (1 : ℝ)))
          (e1 1)
        + Matrix.transpose (measMatrix 1 1 Mdef b2 epsDef)
          * (0 : Matrix (Fin 1 × Bool) (Fin 1 × Bool) ℝ)
          * (measMatrix 1 1 Mdef b2 epsDef))
        = (5 : ℝ) • Matrix.vecMulVec (e1 1) (e1 1) := by
      simp only [Matrix.mul_zero, Matrix.zero_mul, zero_smul, Fin.sum_univ_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp only [one_add_one] <;>
        norm_num [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec,
          dotProduct, e1, measMatrix, Mdef, b2, epsDef, Qdef, Matrix.zero_apply,
          Fin.sum_univ_two, Fin.sum_univ_one, Fintype.sum_prod_type, Fintype.sum_bool]
    rw [hdiag]
    have h := Matrix.posSemidef_vecMulVec_self_star (e1 1)
    simp only [star_trivial] at h
    exact Matrix.PosSemidef.smul h (by norm_num)
  · intro a
    exact zero_le_one
  · intro a b
    exact le_refl 0
  · intro a
    rfl

example : ∀ y : Fin 1 → ℝ, ¬ DataBounds 1 1 Mdef b2 epsDef y := by
  intro y hd
  have h1 := (hd 0).1
  have h2 := (hd 0).2
  norm_num [Mdef, b2, epsDef, Matrix.mulVec, dotProduct, Fin.sum_univ_one] at h1 h2
  linarith

example : ¬∃ X : Matrix (Fin 2) (Fin 2) ℝ,
    RelaxFeasible 1 1 Qdef (measMatrix 1 1 Mdef b2 epsDef) X :=
  ((semidefiniteRelaxation_dataConsistency 1 1 Qdef hQsymm Mdef b2 epsDef).2.2
    1 _ _ _ hDual (by norm_num)).1

example : ¬∃ y : Fin 1 → ℝ, IsSteady 1 Qdef y ∧ DataBounds 1 1 Mdef b2 epsDef y :=
  ((semidefiniteRelaxation_dataConsistency 1 1 Qdef hQsymm Mdef b2 epsDef).2.2
    1 _ _ _ hDual (by norm_num)).2

private def b3 : Fin 1 → ℝ := ![1]

private def S3 : Matrix (Fin 1 × Bool) (Fin 1 × Bool) ℝ :=
  fun a b => match a, b with
    | (_, false), (_, false) => 0
    | (_, false), (_, true) => 1
    | (_, true), (_, false) => 1
    | (_, true), (_, true) => 0

private noncomputable def yMid : Fin 1 → ℝ := ![1 / 2]

private theorem hDataMid : DataBounds 1 1 Mdef b3 epsDef yMid := by
  intro j
  fin_cases j
  norm_num [Mdef, b3, epsDef, yMid, Matrix.mulVec, dotProduct, Fin.sum_univ_one]

private theorem hDual3 : DualFeasible 1 1 0 Qdef (measMatrix 1 1 Mdef b3 epsDef) 1
    (fun _ => 4) 0 S3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [one_add_one]
    have hmat : (0 : Matrix (Fin 2) (Fin 2) ℝ)
        - ((1 : ℝ) • Matrix.vecMulVec (e1 1) (e1 1)
          + (∑ i, (fun _ => (4 : ℝ)) i • Qdef i)
          + Matrix.vecMulVec (e1 1)
            ((Matrix.transpose (measMatrix 1 1 Mdef b3 epsDef)).mulVec 0)
          + Matrix.vecMulVec
            ((Matrix.transpose (measMatrix 1 1 Mdef b3 epsDef)).mulVec 0)
            (e1 1)
          + Matrix.transpose (measMatrix 1 1 Mdef b3 epsDef)
            * S3 * (measMatrix 1 1 Mdef b3 epsDef))
        = !![9 / 2, -4; -4, 4] := by
      simp only [Matrix.mulVec_zero, Matrix.vecMulVec_zero, Matrix.zero_vecMulVec,
        Fin.sum_univ_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp only [one_add_one] <;>
        norm_num [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec,
          dotProduct, e1, measMatrix, Mdef, b3, epsDef, Qdef, S3, Matrix.zero_apply,
          Fin.sum_univ_two, Fin.sum_univ_one, Fintype.sum_prod_type, Fintype.sum_bool]
    have hpsd : (!![9 / 2, -4; -4, 4] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
      have hdecomp : (!![9 / 2, -4; -4, 4] : Matrix (Fin 2) (Fin 2) ℝ)
          = (1 / 2 : ℝ) • Matrix.vecMulVec (e1 1) (e1 1)
            + Matrix.vecMulVec (![2, -2] : Fin 2 → ℝ) (![2, -2] : Fin 2 → ℝ) := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          norm_num [e1, Matrix.vecMulVec_apply, Matrix.add_apply, Matrix.smul_apply]
      rw [hdecomp]
      have h1 := Matrix.posSemidef_vecMulVec_self_star (e1 1)
      have h2 := Matrix.posSemidef_vecMulVec_self_star (![2, -2] : Fin 2 → ℝ)
      simp only [star_trivial] at h1 h2
      exact Matrix.PosSemidef.add (Matrix.PosSemidef.smul h1 (by norm_num)) h2
    rw [hmat]
    exact hpsd
  · intro a
    exact le_refl 0
  · intro a b
    obtain ⟨j1, c1⟩ := a
    obtain ⟨j2, c2⟩ := b
    fin_cases j1
    fin_cases j2
    cases c1 <;> cases c2 <;> norm_num [S3]
  · intro a
    obtain ⟨j, c⟩ := a
    fin_cases j
    cases c <;> rfl

example : ¬∃ X : Matrix (Fin 2) (Fin 2) ℝ,
    RelaxFeasible 1 1 Qdef (measMatrix 1 1 Mdef b3 epsDef) X :=
  ((semidefiniteRelaxation_dataConsistency 1 1 Qdef hQsymm Mdef b3 epsDef).2.2
    1 _ _ _ hDual3 (by norm_num)).1

example : ¬∃ y : Fin 1 → ℝ, IsSteady 1 Qdef y ∧ DataBounds 1 1 Mdef b3 epsDef y :=
  ((semidefiniteRelaxation_dataConsistency 1 1 Qdef hQsymm Mdef b3 epsDef).2.2
    1 _ _ _ hDual3 (by norm_num)).2

end DomainsTest.Biology.SteadyStateDataConsistency
