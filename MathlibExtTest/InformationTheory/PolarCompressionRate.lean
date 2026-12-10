/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PolarCompressionRate
import MathlibExt.Probability.ProbabilityMassFunction.Uniform

open InformationTheory InformationTheory.PolarCompression Finset Real

private noncomputable abbrev fair := PMF.uniformFintype Bool
private def repeatBit (b : Bool) (_ : Fin 2) := b
private noncomputable abbrev W := fair.map repeatBit

private theorem fair_entropy : shannonEntropy fair = 1 := by
  rw [shannonEntropy_eq_binEntropy_div_log_two]
  simp [fair, PMF.uniformFintype_apply, ENNReal.toReal_inv, binEntropy_two_inv,
    (log_pos one_lt_two).ne']

-- The two marginals are both fair, but the second bit is already known from the prefix.
-- A threshold of one retains the first bit *at* equality and drops the second.
example : prefixBitEntropy W 0 = 1 ∧ prefixBitEntropy W 1 = 0 ∧
    storedCoordinates W 1 = {0} := by
  classical
  let f (b : Bool) : (Fin 0 → Bool) × Bool := (fun _ ↦ false, b)
  have hf : Function.Injective f := fun _ _ h ↦ congrArg Prod.snd h
  have h := shannonEntropy_eq_add_finiteConditionalEntropy (fair.map f)
  rw [shannonEntropy_map_of_injective _ _ hf, fair_entropy, PMF.map_comp] at h
  change 1 = shannonEntropy (fair.map (Function.const Bool (fun _ : Fin 0 ↦ false))) + _ at h
  rw [shannonEntropy_map_const, zero_add] at h
  have h₀ : prefixBitEntropy W 0 = 1 := by
    rw [prefixBitEntropy, PMF.map_comp, h]
    congr 2
    funext b
    exact Prod.ext (funext fun j ↦ Fin.elim0 (show Fin 0 from j)) rfl
  have hall := sum_prefixBitEntropy W
  rw [Fin.sum_univ_two, h₀, shannonEntropy_map_of_injective fair repeatBit
    (fun _ _ he ↦ congrFun he 0), fair_entropy] at hall
  have h₁ : prefixBitEntropy W 1 = 0 := by linarith
  refine ⟨h₀, h₁, ?_⟩
  ext i
  fin_cases i <;> simp [storedCoordinates, h₀, h₁]

-- At an endpoint bias, every invertible transform still has zero entropy. With positive
-- threshold below one no position is stored, for any positive block length.
example {n : ℕ} (hn : 0 < n) (T : (Fin n → Bool) ≃ (Fin n → Bool)) :
    let V := ((PMF.pure false).iidTuple n).map T
    (storedCoordinates V (1 / 4)).card / (n : ℝ) = 0 := by
  intro V
  have H := sum_prefixBitEntropy_iid (PMF.pure false) n T
  have H0 : ∑ i, prefixBitEntropy V i = 0 := by simpa [PMF.pure_apply] using H
  have hz (i : Fin n) : prefixBitEntropy V i = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun j _ ↦ finiteConditionalEntropy_nonneg _)).mp H0 i (mem_univ _)
  have B : (univ.filter (fun i ↦ 1 / 4 ≤ prefixBitEntropy V i ∧
        prefixBitEntropy V i ≤ 1 - 1 / 4)).card = 0 := by simp [hz]
  have hbound := iid_threshold_rate hn (PMF.pure false) T (δ := 0) (τ := 1 / 4)
    (by norm_num) (by norm_num) (by
      rw [B]; simp)
  apply le_antisymm _ (by positivity)
  simpa [V, PMF.pure_apply] using hbound.2
