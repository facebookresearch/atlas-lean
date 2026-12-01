/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.IndividualFairnessBias
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Semantic tests for `maximalBias`: they use only the definition and landed lemmas,
never the new theorems, except the last `example`, which only checks that the
equality theorem instantiates.

Two points `0, 1`, `S = δ₀`, `T = δ₁`.
* `d01` (distance 1): `maximalBias = 1 = earthmover` (independent check of Theorem 3.3).
* `d02` (distance 2): `maximalBias ≤ 1 < 2 ≤ earthmover`, so inequality (10) is false without
  the hypothesis `d ≤ 1` (necessity control).
* `dHalf` (distance 1/2): the binding case `maximalBias = earthmover = 1/2` on both sides.
* A negative-`d` fixture: no classifier is fair, and the bias is the junk value `0`.
-/

open Cslib.MachineLearning.IndividualFairness MathlibExt.Probability.FiniteTransport
open MathlibExt.Probability.MarkovMixing (tvDist)
open scoped Matrix

namespace IndFairProbe

def d01 : Fin 2 → Fin 2 → ℝ := fun x y => if x = y then 0 else 1
def d02 : Fin 2 → Fin 2 → ℝ := fun x y => if x = y then 0 else 2
def δ0 : Fin 2 → ℝ := fun x => if x = 0 then 1 else 0
def δ1 : Fin 2 → ℝ := fun x => if x = 1 then 1 else 0
def ind : Fin 2 → Fin 2 → ℝ := fun x o => if x = o then 1 else 0

theorem hδ0 : IsDist δ0 := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [δ0]
  · simp [δ0]

theorem hδ1 : IsDist δ1 := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [δ1]
  · simp [δ1]

theorem d01_hyps : (∀ x, d01 x x = 0) ∧ (∀ x y, d01 x y = d01 y x) ∧
    (∀ x y z, d01 x z ≤ d01 x y + d01 y z) ∧ (∀ x y, d01 x y ≤ 1) := by
  refine ⟨fun x => by simp [d01], fun x y => ?_, fun x y z => ?_, fun x y => ?_⟩
  · fin_cases x <;> fin_cases y <;> simp [d01]
  · fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [d01]
  · fin_cases x <;> fin_cases y <;> norm_num [d01]

theorem value_eq (M : Fin 2 → Fin 2 → ℝ) :
    (δ0 ᵥ* Matrix.of M) 0 - (δ1 ᵥ* Matrix.of M) 0 = M 0 0 - M 1 0 := by
  simp [Matrix.vecMul, dotProduct, δ0, δ1]

theorem value_le_one {d : Fin 2 → Fin 2 → ℝ} {M : Fin 2 → Fin 2 → ℝ}
    (hM : IsLipschitzFair d M) : (δ0 ᵥ* Matrix.of M) 0 - (δ1 ᵥ* Matrix.of M) 0 ≤ 1 := by
  rw [value_eq]
  have hs := (hM.1 0).2
  have hn := (hM.1 0).1 1
  have h10 := (hM.1 1).1 0
  simp only [Fin.sum_univ_two] at hs
  linarith

theorem maximalBias_le_one_of_nonempty {d : Fin 2 → Fin 2 → ℝ}
    (hne : Nonempty {M : Fin 2 → Fin 2 → ℝ // IsLipschitzFair d M}) :
    maximalBias d δ0 δ1 ≤ 1 :=
  ciSup_le fun M => value_le_one M.2

theorem one_le_earthmover {d : Fin 2 → Fin 2 → ℝ} {c : ℝ} (hc : ∀ x y, x ≠ y → c ≤ d x y)
    (hc0 : 0 ≤ c) (hdiag : ∀ x, 0 ≤ d x x) : c ≤ earthmover d ⟨δ0, hδ0⟩ ⟨δ1, hδ1⟩ := by
  apply le_earthmover
  intro π hπ
  obtain ⟨hnn, hrow, hcol⟩ := hπ
  have r0 := hrow 0
  have r1 := hrow 1
  have c0 := hcol 0
  have c1 := hcol 1
  simp [Fin.sum_univ_two, δ0, δ1] at r0 r1 c0 c1
  have h00 := hnn 0 0
  have h01 := hnn 0 1
  have h10 := hnn 1 0
  have h11 := hnn 1 1
  have e01 := hc 0 1 (by decide)
  have e10 := hc 1 0 (by decide)
  have g0 := hdiag 0
  have g1 := hdiag 1
  simp only [transportCost, Fin.sum_univ_two]
  nlinarith [mul_nonneg h00 g0, mul_nonneg h11 g1, mul_le_mul_of_nonneg_left e01 h01,
    mul_le_mul_of_nonneg_left e10 h10]

/-! `d02`: inequality (10) fails without `d ≤ 1`. -/

theorem d02_hyps : (∀ x, d02 x x = 0) ∧ (∀ x y, d02 x y = d02 y x) ∧
    (∀ x y z, d02 x z ≤ d02 x y + d02 y z) ∧ ¬ (∀ x y, d02 x y ≤ 1) := by
  refine ⟨fun x => by simp [d02], fun x y => ?_, fun x y z => ?_, ?_⟩
  · fin_cases x <;> fin_cases y <;> simp [d02]
  · fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [d02]
  · intro h
    have h01 := h 0 1
    norm_num [d02] at h01

theorem d02_nonneg : ∀ x y, 0 ≤ d02 x y := by
  intro x y
  fin_cases x <;> fin_cases y <;> norm_num [d02]

theorem maximalBias_d02_le_one : maximalBias d02 δ0 δ1 ≤ 1 :=
  maximalBias_le_one_of_nonempty ⟨⟨fun _ => δ0, isLipschitzFair_const d02_nonneg δ0 hδ0⟩⟩

theorem two_le_earthmover_d02 : 2 ≤ earthmover d02 ⟨δ0, hδ0⟩ ⟨δ1, hδ1⟩ :=
  one_le_earthmover (fun x y hxy => by simp [d02, hxy]) (by norm_num)
    (fun x => by simp [d02])

theorem not_ineq10_d02 :
    ¬ (earthmover d02 ⟨δ0, hδ0⟩ ⟨δ1, hδ1⟩ ≤ maximalBias d02 δ0 δ1) := by
  intro h
  linarith [two_le_earthmover_d02, maximalBias_d02_le_one]

/-! `d01`: both sides equal `1`. -/

theorem ind_fair : IsLipschitzFair d01 ind := by
  refine ⟨fun x => ⟨fun o => ?_, ?_⟩, fun x y => ?_⟩
  · fin_cases x <;> fin_cases o <;> simp [ind]
  · fin_cases x <;> simp [ind]
  · fin_cases x <;> fin_cases y <;> norm_num [tvDist, ind, d01, Fin.sum_univ_two]

theorem maximalBias_d01_eq_one : maximalBias d01 δ0 δ1 = 1 := by
  refine le_antisymm (maximalBias_le_one_of_nonempty ⟨⟨ind, ind_fair⟩⟩) ?_
  have hbdd : BddAbove (Set.range fun M : {M : Fin 2 → Fin 2 → ℝ // IsLipschitzFair d01 M} =>
      (δ0 ᵥ* Matrix.of M.1) 0 - (δ1 ᵥ* Matrix.of M.1) 0) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨M, rfl⟩
    exact value_le_one M.2
  refine le_trans ?_ (le_ciSup hbdd ⟨ind, ind_fair⟩)
  rw [value_eq]
  simp [ind]

theorem earthmover_d01_eq_one : earthmover d01 ⟨δ0, hδ0⟩ ⟨δ1, hδ1⟩ = 1 := by
  refine le_antisymm ?_ (one_le_earthmover (fun x y hxy => by simp [d01, hxy]) (by norm_num)
    (fun x => by simp [d01]))
  have hπ : IsCoupling δ0 δ1 (fun x y => if x = 0 ∧ y = 1 then 1 else 0) := by
    refine ⟨fun x y => ?_, fun x => ?_, fun y => ?_⟩
    · dsimp only
      split_ifs <;> norm_num
    · fin_cases x <;> simp [δ0]
    · fin_cases y <;> simp [δ1]
  refine le_trans (earthmover_le_transportCost (S := ⟨δ0, hδ0⟩) (T := ⟨δ1, hδ1⟩) hπ) ?_
  simp [transportCost, Fin.sum_univ_two, d01]

theorem d01_independent_check :
    maximalBias d01 δ0 δ1 = earthmover d01 ⟨δ0, hδ0⟩ ⟨δ1, hδ1⟩ := by
  rw [maximalBias_d01_eq_one, earthmover_d01_eq_one]

/-! `dHalf` (distance `1/2`): the Lipschitz clause binds, and both sides equal `1/2`. -/

noncomputable def dHalf : Fin 2 → Fin 2 → ℝ := fun x y => if x = y then 0 else 1 / 2
noncomputable def soft : Fin 2 → Fin 2 → ℝ := fun x o => if x = o then 3 / 4 else 1 / 4

theorem soft_fair : IsLipschitzFair dHalf soft := by
  refine ⟨fun x => ⟨fun o => ?_, ?_⟩, fun x y => ?_⟩
  · fin_cases x <;> fin_cases o <;> norm_num [soft]
  · fin_cases x <;> simp [soft] <;> norm_num
  · fin_cases x <;> fin_cases y <;> norm_num [tvDist, soft, dHalf, Fin.sum_univ_two]

theorem value_le_half {M : Fin 2 → Fin 2 → ℝ} (hM : IsLipschitzFair dHalf M) :
    (δ0 ᵥ* Matrix.of M) 0 - (δ1 ᵥ* Matrix.of M) 0 ≤ 1 / 2 := by
  rw [value_eq]
  have h01 := hM.2 0 1
  have hs0 := (hM.1 0).2
  have hs1 := (hM.1 1).2
  simp only [Fin.sum_univ_two] at hs0 hs1
  rw [tvDist, Fin.sum_univ_two] at h01
  have heq : |M 0 1 - M 1 1| = |M 0 0 - M 1 0| := by
    have h1 : M 0 1 = 1 - M 0 0 := by linarith
    have h2 : M 1 1 = 1 - M 1 0 := by linarith
    rw [h1, h2]
    rw [show (1 : ℝ) - M 0 0 - (1 - M 1 0) = -(M 0 0 - M 1 0) by ring, abs_neg]
  rw [heq] at h01
  have hd : dHalf 0 1 = 1 / 2 := by norm_num [dHalf]
  rw [hd] at h01
  linarith [le_abs_self (M 0 0 - M 1 0)]

theorem maximalBias_dHalf_eq : maximalBias dHalf δ0 δ1 = 1 / 2 := by
  have : Nonempty {M : Fin 2 → Fin 2 → ℝ // IsLipschitzFair dHalf M} :=
    ⟨⟨soft, soft_fair⟩⟩
  refine le_antisymm (ciSup_le fun M => value_le_half M.2) ?_
  have hbdd : BddAbove (Set.range fun M : {M : Fin 2 → Fin 2 → ℝ // IsLipschitzFair dHalf M} =>
      (δ0 ᵥ* Matrix.of M.1) 0 - (δ1 ᵥ* Matrix.of M.1) 0) := by
    refine ⟨1 / 2, ?_⟩
    rintro _ ⟨M, rfl⟩
    exact value_le_half M.2
  refine le_trans ?_ (le_ciSup hbdd ⟨soft, soft_fair⟩)
  rw [value_eq]
  norm_num [soft]

theorem earthmover_dHalf_eq : earthmover dHalf ⟨δ0, hδ0⟩ ⟨δ1, hδ1⟩ = 1 / 2 := by
  refine le_antisymm ?_ (one_le_earthmover (fun x y hxy => by simp [dHalf, hxy])
    (by norm_num) (fun x => by simp [dHalf]))
  have hπ : IsCoupling δ0 δ1 (fun x y => if x = 0 ∧ y = 1 then 1 else 0) := by
    refine ⟨fun x y => ?_, fun x => ?_, fun y => ?_⟩
    · dsimp only
      split_ifs <;> norm_num
    · fin_cases x <;> simp [δ0]
    · fin_cases y <;> simp [δ1]
  refine le_trans (earthmover_le_transportCost (S := ⟨δ0, hδ0⟩) (T := ⟨δ1, hδ1⟩) hπ) ?_
  simp [transportCost, Fin.sum_univ_two, dHalf]

theorem dHalf_independent_check :
    maximalBias dHalf δ0 δ1 = earthmover dHalf ⟨δ0, hδ0⟩ ⟨δ1, hδ1⟩ := by
  rw [maximalBias_dHalf_eq, earthmover_dHalf_eq]

/-! Junk value: no binary classifier is fair for a negative `d`, and the value is `0`. -/

theorem maximalBias_neg : maximalBias (fun _ _ : Fin 2 => (-1 : ℝ)) δ0 δ1 = 0 := by
  unfold maximalBias
  have : IsEmpty {M : Fin 2 → Fin 2 → ℝ // IsLipschitzFair (fun _ _ : Fin 2 => (-1 : ℝ)) M} :=
    ⟨fun ⟨M, hM⟩ => by
      have h1 := hM.2 0 0
      have h0 := tvDist_nonneg (M 0) (M 0)
      simp only at h1
      linarith⟩
  exact Real.iSup_of_isEmpty _

/-- Instantiation: the equality theorem applies to this instance. -/
example : maximalBias d01 δ0 δ1 = earthmover d01 ⟨δ0, hδ0⟩ ⟨δ1, hδ1⟩ :=
  maximalBias_eq_earthmover d01_hyps.1 d01_hyps.2.1 d01_hyps.2.2.1 d01_hyps.2.2.2 hδ0 hδ1

end IndFairProbe

#print axioms IndFairProbe.not_ineq10_d02
#print axioms IndFairProbe.d01_independent_check
#print axioms IndFairProbe.maximalBias_neg
#print axioms maximalBias_mem_Icc
#print axioms tvDist_vecMul_le_maximalBias
#print axioms maximalBias_le_earthmover
#print axioms earthmover_le_maximalBias
#print axioms maximalBias_eq_earthmover
