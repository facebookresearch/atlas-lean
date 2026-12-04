/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CenteredBinomialTail
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Bernoulli

open MeasureTheory ProbabilityTheory
open scoped unitInterval

private abbrev Ω := Fin 2 → Bool

private noncomputable def half : I := ⟨1 / 2, by norm_num [Set.mem_Icc]⟩

private noncomputable abbrev coin : Measure Bool := bernoulliMeasure true false half

private noncomputable abbrev μ : Measure Ω := Measure.pi (fun _ : Fin 2 => coin)

private noncomputable def bit (b : Bool) : ℝ := if b then 1 else 0

private noncomputable def X (i : Fin 2 × Fin 1) (ω : Ω) : ℝ := bit (ω i.1)

private theorem measureReal_outcome (ω : Ω) : μ.real {ω} = 1 / 4 := by
  have hcoin (b : Bool) : coin.real {b} = 1 / 2 := by
    classical
    cases b <;> norm_num [bernoulliMeasure_real_apply, half, unitInterval.symm]
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod, Fin.prod_univ_two]
  change coin.real {ω 0} * coin.real {ω 1} = _
  rw [hcoin, hcoin]
  norm_num

-- At the inclusive endpoint, exactly 10 and 01 contribute, each with mass 1/4.
private theorem measureReal_tail_one : μ.real {ω | 1 ≤ |X (0, 0) ω - X (1, 0) ω|} = 1 / 2 := by
  let a : Ω := fun j => decide (j = 0)
  let b : Ω := fun j => decide (j = 1)
  have houtcome (x y : Ω) : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
    rw [funext_iff, Fin.forall_fin_two]
  have hevent : {ω | (1 : ℝ) ≤ |X (0, 0) ω - X (1, 0) ω|} = ({a} : Set Ω) ∪ {b} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, houtcome]
    cases h0 : ω 0 <;> cases h1 : ω 1 <;> norm_num [X, bit, a, b, h0, h1]
  have hd : Disjoint ({a} : Set Ω) {b} := by simp [houtcome, a, b]
  rw [hevent, measureReal_union hd (measurableSet_singleton b), measureReal_outcome,
    measureReal_outcome]
  norm_num

example : μ.real {ω | 1 ≤ |X (0, 0) ω - X (1, 0) ω|} ≤ 4 * Real.exp (-(1 : ℝ) ^ 2 / 2) := by
  rw [measureReal_tail_one]
  have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
  norm_num at h ⊢
  linarith

-- Beyond the support, all four outcomes are excluded.
private theorem measureReal_tail_two : μ.real {ω | 2 ≤ |X (0, 0) ω - X (1, 0) ω|} = 0 := by
  have hevent : {ω | (2 : ℝ) ≤ |X (0, 0) ω - X (1, 0) ω|} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false]
    cases h0 : ω 0 <;> cases h1 : ω 1 <;> norm_num [X, bit, h0, h1]
  rw [hevent, measureReal_empty]

example : μ.real {ω | 2 ≤ |X (0, 0) ω - X (1, 0) ω|} ≤ 4 * Real.exp (-(2 : ℝ) ^ 2 / 2) := by
  rw [measureReal_tail_two]
  positivity

-- Client of the public theorem on the actual product of two fair coins.
example : μ.real {ω | 1 ≤ |X (0, 0) ω - X (1, 0) ω|} ≤ 4 * Real.exp (-(1 : ℝ) ^ 2 / 2) := by
  have hb : Measurable bit := Measurable.of_discrete
  have hind : iIndepFun (fun (j : Fin 2) (ω : Ω) => bit (ω j)) μ :=
    iIndepFun_pi (X := fun _ => bit) (fun _ => hb.aemeasurable)
  have hX : iIndepFun X μ :=
    hind.precomp (g := Prod.fst) (fun _ _ h => Prod.ext h (Subsingleton.elim _ _))
  have hmeas (i : Fin 2 × Fin 1) : AEMeasurable (X i) μ :=
    (hb.comp (measurable_pi_apply i.1)).aemeasurable
  have hbit (i : Fin 2 × Fin 1) : ∀ᵐ ω ∂μ, X i ω = 0 ∨ X i ω = 1 :=
    Filter.Eventually.of_forall (fun ω => by cases h : ω i.1 <;> simp [X, bit, h])
  have hmean (i : Fin 2 × Fin 1) : ∫ ω, X i ω ∂μ = 1 / 2 := by
    change ∫ ω : Ω, bit (ω i.1) ∂μ = _
    rw [integral_comp_eval (i := i.1) hb.aestronglyMeasurable, integral_bernoulliMeasure]
    norm_num [bit, half]
  simpa only [Fin.sum_univ_one, Nat.cast_one, mul_one] using
    measureReal_abs_sub_bit_sums_ge_le (by decide : 0 < 1) hX hmeas hbit hmean
      (by norm_num : (0 : ℝ) < 1)
