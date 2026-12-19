/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.BB84MonogamyGame
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

noncomputable section

open Matrix Finset Complex BB84Monogamy Cslib.Crypto.Wiesner
open scoped Matrix Kronecker

namespace BB84MonogamyExamples

/-- Computational words for the independent comparison strategy. -/
private abbrev W (n : ℕ) := Fin n → Qubit

/-- Isometry that records computational-basis words identically in two registers. -/
private def copyMatrix (n : ℕ) : Matrix (W n × W n) (W n) ℂ :=
  .of fun v x ↦ if v = (x,x) then 1 else 0

private lemma good (n : ℕ) : (copyMatrix n)ᴴ * copyMatrix n = 1 := by
  ext i j; by_cases h:i=j <;> simp [copyMatrix, Matrix.mul_apply, Matrix.one_apply, apply_ite,
    h, Ne.symm]

/-- The computational-basis copying channel, without knowledge of the preparation basis. -/
private def copyZ (n : ℕ) : CPTPMap (W n) (W n × W n) where
  toLinearMap := MatrixMap.conj (copyMatrix n)
  cp := MatrixMap.congruence_CP _
  TP := by
    intro Z; change (copyMatrix n * Z * (copyMatrix n)ᴴ).trace = Z.trace
    rw [Matrix.trace_mul_cycle, good, one_mul]

private lemma correctDiagonal {n : ℕ} (x : W n) (Z : Matrix (W n) (W n) ℂ) :
    ((((copyZ n).map Z) * (((classicalReadout n).mats x).mat ⊗ₖ
      ((classicalReadout n).mats x).mat)).trace) = Z x x := by
  have eff (v u : W n × W n) : (((classicalReadout n).mats x).mat ⊗ₖ
      ((classicalReadout n).mats x).mat) v u = if v=(x,x) ∧ u=(x,x) then 1 else 0 := by
    obtain ⟨i,j⟩ := v; obtain ⟨k,l⟩ := u
    simp [classicalReadout, HermitianMat.diagonal, Matrix.diagonal_apply]; split_ifs <;> simp_all
  change (∑ u, ∑ v, ((copyZ n).map Z) u v *
    (((classicalReadout n).mats x).mat ⊗ₖ ((classicalReadout n).mats x).mat) v u) = _
  simp only [eff, ite_and, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  change (copyMatrix n * Z * (copyMatrix n)ᴴ) (x,x) (x,x) = _
  simp [copyMatrix, Matrix.mul_apply, apply_ite, ite_mul]

-- The comparison channel is not restricted to classical outputs: splitting |+⟩ gives
-- a coherent Bell pair, whose (00,11) density entry is 1/2 rather than zero.
example : let z : W 1 := fun _ ↦ 0; let o : W 1 := fun _ ↦ 1
    (copyZ 1).map (noteState z o).m (z,z) (o,o) = 1/2 := by
  intro z o
  have entry (Z : Matrix (W 1) (W 1) ℂ) : (copyZ 1).map Z (z,z) (o,o) = Z z o := by
    change (copyMatrix 1 * Z * (copyMatrix 1)ᴴ) (z,z) (o,o) = _
    simp [copyMatrix, Matrix.mul_apply, apply_ite, ite_mul]
  rw [entry, noteState_apply]
  have ht : (↑(Real.sqrt 2):ℂ) * ↑(Real.sqrt 2) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0:ℝ)≤2)
  norm_num [o, z, Qubit.H, ← _root_.mul_inv_rev, ht]

-- The suboptimal computational strategy wins with probability 1 on a computational bit,
-- but only 1/2 on a Hadamard bit. Average over the actual product state and both readouts.
private lemma compValue (n : ℕ) : winProbability (copyZ n)
    (fun _ ↦ classicalReadout n) (fun _ ↦ classicalReadout n) = (3/4 : ℝ)^n := by
  have h (t x : W n) : ((noteState x t).m x x).re = ∏ i, if t i = 0 then 1 else (1/2:ℝ) := by
    rw [noteState_apply]
    have loc (t x : Qubit) : (if t=0 then (1:Matrix Qubit Qubit ℂ) else ↑Qubit.H) x x *
        (starRingEnd ℂ) ((if t=0 then (1:Matrix Qubit Qubit ℂ) else ↑Qubit.H) x x) =
        ((if t=0 then 1 else 1/2 : ℝ) : ℂ) := by
      have ht : (↑(Real.sqrt 2):ℂ) * ↑(Real.sqrt 2) = 2 := by
        exact_mod_cast Real.mul_self_sqrt (by norm_num : (0:ℝ)≤2)
      fin_cases t <;> fin_cases x <;> norm_num [Qubit.H, ← _root_.mul_inv_rev, ht]
    have he := Finset.prod_congr (s₁:=Finset.univ) rfl (fun i _ ↦ loc (t i) (x i))
    rw [he, ← Complex.ofReal_prod, Complex.ofReal_re]
  have total : (∑ t : W n, ∏ i, if t i=0 then 1 else (1/2:ℝ)) = (3/2:ℝ)^n := by
    rw [←Fintype.prod_sum (fun (_:Fin n) (v:Qubit) ↦ if v=0 then 1 else (1/2:ℝ))]
    norm_num [Fin.sum_univ_two, div_pow]
  unfold winProbability
  have summand (t x : W n) := congrArg Complex.re (correctDiagonal x (noteState x t).m)
  simp only [Matrix.kronecker, summand, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, total]
  have hc : Fintype.card (W n)=2^n := by simp [W, Qubit, Fintype.card_pi]
  rw [hc]; push_cast; rw [div_pow, div_pow]; field_simp; ring_nf
  rw [Nat.mul_comm, pow_mul]; norm_num

example : winProbability (copyZ 2) (fun _ ↦ classicalReadout 2)
    (fun _ ↦ classicalReadout 2) = 9/16 := by rw [compValue]; norm_num

-- The Breidbart strategy does better on average, including for a mixed two-bit basis and label.
example : let t : W 2 := ![0,1]; let x : W 2 := ![1,0]
    (((breidbartChannel 2).map (noteState x t).m * (((classicalReadout 2).mats x).mat ⊗ₖ
      ((classicalReadout 2).mats x).mat)).trace).re = (3 + 2*√2)/8 := by
  dsimp only; rw [breidbart_success]; field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

example : winProbability (copyZ 0) (fun _ ↦ classicalReadout 0)
    (fun _ ↦ classicalReadout 0) = 1 := by rw [compValue, pow_zero]

end BB84MonogamyExamples
