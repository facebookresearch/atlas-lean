/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.FiniteSampleAverageApproximation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace MathlibExt.Analysis.Convex

private noncomputable def empirical {X S : Type*} (C : X → S → ℝ) (draw : ℕ → S)
    (n : ℕ) (x : X) : ℝ :=
  (∑ i ∈ Finset.range n, C x (draw i)) / (n : ℝ)

private noncomputable def loss (x : Fin 3) (_ : Unit) : ℝ :=
  if x = 2 then 2 else 0

private noncomputable def population (x : Fin 3) : ℝ :=
  ∫ ω, loss x ω ∂(Measure.dirac ())

private lemma population_eq : population = fun x => loss x () := by
  funext x
  simp [population]

private lemma empirical_eq {n : ℕ} (hn : 0 < n) :
    empirical loss (fun _ => ()) n = fun x => loss x () := by
  funext x
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [empirical, Finset.sum_const, nsmul_eq_mul, hn']

-- With no draws, every decision ties at zero, but the maximum error is 2.
example : ‖empirical loss (fun _ => ()) 0 - population‖ = 2 := by
  rw [population_eq]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    intro x
    by_cases hx : x = 2 <;> norm_num [empirical, loss, hx, Real.norm_eq_abs]
  · simpa [empirical, loss, Real.norm_eq_abs] using
      (norm_le_pi_norm (empirical loss (fun _ => ()) 0 - (fun x => loss x ())) (2 : Fin 3))

-- Every positive sample size gives zero maximum error, independently of the consistency theorem.
example : Tendsto (fun n => ‖empirical loss (fun _ => ()) n - population‖) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp [empirical_eq hn, population_eq]

private lemma minimizers_loss :
    {x | IsMinOn (fun x => loss x ()) Set.univ x} = {x : Fin 3 | x ≠ 2} := by
  ext x
  simp only [Set.mem_ofPred_eq, isMinOn_univ_iff]
  constructor
  · intro hx h
    have hle := hx 0
    norm_num [loss, h] at hle
  · intro hx y
    by_cases hy : y = 2 <;> norm_num [loss, hx, hy]

-- Both tied optimizers persist in this example; the third decision is excluded at every n > 0.
example : (∀ x, IsMinOn (empirical loss (fun _ => ()) 0) Set.univ x) ∧
    {x | IsMinOn population Set.univ x} = {x : Fin 3 | x ≠ 2} ∧
    ∀ n > 0, {x | IsMinOn (empirical loss (fun _ => ()) n) Set.univ x} = {x : Fin 3 | x ≠ 2} := by
  refine ⟨fun x => isMinOn_univ_iff.mpr (fun y => by simp [empirical]), ?_, ?_⟩
  · rw [population_eq, minimizers_loss]
  · intro n hn
    rw [empirical_eq hn, minimizers_loss]

private noncomputable def prefixLoss (x : Fin 3) (b : Bool) : ℝ :=
  if x = 0 then 0 else if x = 1 then (if b then 1 else 0) else if b then -1 else 2

private def prefixDraw (i : ℕ) : Bool := decide (i = 0)

-- For the deterministic prefix [true, false], the objectives change from (0, 1, -1) to
-- (0, 1/2, 1/2). The minimizer switches from 2 to 0. At the reference draw false the
-- true minimizers are 0 and 1, so this also tests the direction of the eventual inclusion.
example :
    {x | IsMinOn (empirical prefixLoss prefixDraw 1) Set.univ x} = {2} ∧
    {x | IsMinOn (empirical prefixLoss prefixDraw 2) Set.univ x} = {0} ∧
    {x | IsMinOn (fun x => prefixLoss x false) Set.univ x} = {x : Fin 3 | x ≠ 2} := by
  have h₁ (x : Fin 3) : empirical prefixLoss prefixDraw 1 x = prefixLoss x true := by
    simp [empirical, prefixDraw]
  have h₂ (x : Fin 3) : empirical prefixLoss prefixDraw 2 x = if x = 0 then 0 else 1 / 2 := by
    fin_cases x <;> norm_num [empirical, prefixDraw, prefixLoss, Finset.sum_range_succ]
  have false_eq (x : Fin 3) : prefixLoss x false = loss x () := by
    fin_cases x <;> norm_num [prefixLoss, loss]
  refine ⟨?_, ?_, by simpa only [false_eq] using minimizers_loss⟩
  all_goals
    ext x
    simp only [Set.mem_ofPred_eq, isMinOn_univ_iff, Set.mem_singleton_iff]
  · constructor
    · intro hx
      specialize hx 2
      fin_cases x <;> first | rfl | (exfalso; norm_num [h₁, prefixLoss] at hx)
    · rintro rfl y
      fin_cases y <;> norm_num [h₁, prefixLoss]
  · constructor
    · intro hx
      specialize hx 0
      fin_cases x <;> first | rfl | (exfalso; norm_num [h₂] at hx)
    · rintro rfl y
      by_cases hy : y = 0 <;> norm_num [h₂, hy]

-- Public client: the sample is constant on the one-point probability space.
example :
    ∀ᵐ _ω ∂(Measure.dirac ()),
      Tendsto (fun n => ‖empirical loss (fun _ => ()) n - population‖) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, {x | IsMinOn (empirical loss (fun _ => ()) n) Set.univ x} ⊆
        {x | IsMinOn population Set.univ x} := by
  let draw : ℕ → Unit → Unit := fun _ _ => ()
  refine ae_finite_sample_average_consistency (μ := Measure.dirac ()) draw loss ?_ ?_ ?_
  · classical
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro I A _
    simp only [Measure.dirac_apply, Set.indicator_apply, Pi.one_apply, Set.mem_iInter,
      Finset.prod_boole]
  · exact fun _ => IdentDistrib.refl measurable_const.aemeasurable
  · intro x
    exact integrable_const (loss x ())

end MathlibExt.Analysis.Convex
