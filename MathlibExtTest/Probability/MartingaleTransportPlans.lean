/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MartingaleTransportPlans
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Data.Fin.VecNotation

/-! # Two four-atom plans with the same marginals -/

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Analysis.OptimalTransportWanted.Analysis (Couplings)
open WantedExt.Probability.MartingaleTransportPlans

private noncomputable abbrev U : Measure (Fin 4) := Measure.uniformOfFinset Finset.univ
private instance : IsProbabilityMeasure U := ⟨by
  norm_num [U, Measure.uniformOfFinset_apply]; exact ENNReal.div_self (by norm_num) (by norm_num)⟩

private def start : Fin 4 → ℝ := ![-1, -1, 1, 1]
private def finish : Fin 4 → ℝ := ![-3, 1, -1, 3]
private def crossed : Fin 4 → ℝ := ![-1, 1, -1, 1]
private noncomputable abbrev joint (x : Fin 4 → ℝ) := U.map fun i ↦ (x i, finish i)

private lemma mean (f : Fin 4 → ℝ) : (∫ i, f i ∂U) = (f 0 + f 1 + f 2 + f 3) / 4 := by
  rw [integral_fintype Integrable.of_finite, Fin.sum_univ_four]
  simp [measureReal_def, U, Measure.uniformOfFinset_apply_singleton, smul_eq_mul]; ring

private lemma int (f : Fin 4 → ℝ) : Integrable id (U.map f) :=
  (integrable_map_measure aestronglyMeasurable_id
    Measurable.of_discrete.aemeasurable).mpr .of_finite

-- Both laws give first-coordinate values ±1 with equal mass, and second-coordinate values
-- -3, -1, 1, 3 with equal mass. Swapping two first-coordinate labels leaves these laws
-- unchanged but destroys the conditional mean on each of the two rows.
example :
    let μ := U.map start
    let ν := U.map finish
    let M := (martingaleTransportPlans μ ν (int start) (int finish)).val
    joint start ∈ M ∧ joint crossed ∈ Couplings μ ν ∧ joint crossed ∉ M := by
  intro μ ν M
  classical
  have marg : U.map crossed = μ := by
    let s : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    have pre : crossed = start ∘ s := by
      funext i; fin_cases i <;>
        norm_num [s, start, crossed, Equiv.swap_apply_def, Function.comp_def]
    have pres : U.map s = U := by
      apply Measure.ext_iff_singleton.mpr; intro i
      rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton i),
        show (s ⁻¹' {i}) = {s.symm i} by ext j; exact s.eq_symm_apply.symm]
      simp [U]
    rw [pre, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, pres]
  have cp (x : Fin 4 → ℝ) (h : U.map x = μ) : joint x ∈ Couplings μ ν :=
    ⟨inferInstance, (Measure.fst_map_prodMk .of_discrete .of_discrete).trans h,
      Measure.snd_map_prodMk .of_discrete .of_discrete⟩
  have moment (x : Fin 4 → ℝ) (g : ℝ → ℝ) (hg : Measurable g) :
      (∫ p, g p.1 * (p.2 - p.1) ∂joint x) =
        ∫ i, g (x i) * (finish i - x i) ∂U :=
    integral_map Measurable.of_discrete.aemeasurable
      ((hg.comp measurable_fst).mul (measurable_snd.sub measurable_fst)).aestronglyMeasurable
  refine ⟨(mem_iff_bounded_tests ..).mpr ⟨cp start rfl, fun g hg _ ↦ ?_⟩, cp crossed marg, ?_⟩
  · rw [moment start g hg, mean]; norm_num [start, finish]
  · intro hbad
    let g := (Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ))
    have hg : Measurable g := measurable_const.indicator measurableSet_Ioi
    have hb (x : ℝ) : |g x| ≤ 1 := by by_cases hx : 0 < x <;> simp [g, hx]
    have hz := ((mem_iff_bounded_tests ..).mp hbad).2 g hg ⟨1, hb⟩
    rw [moment crossed g hg, mean] at hz
    norm_num [g, indicator, crossed, finish] at hz

-- The signed `EReal` convention agrees with the ordinary value for the zero cost.
example (π : Measure (ℝ × ℝ)) : martingaleTransportCost (fun _ => 0) π = 0 := by
  exact martingaleTransportCost_zero π

-- The sufficient integrability theorem exposes that admissible coupling costs are not `-∞`.
example {μ ν : Measure ℝ} {c : ℝ × ℝ → ℝ} (hc : IsAdmissibleMartingaleCost μ ν c)
    {π : Measure (ℝ × ℝ)} (hπ : π ∈ Couplings μ ν) :
    martingaleTransportCost c π ≠ ⊥ :=
  martingaleTransportCost_ne_bot hc hπ

-- The canonical conditional distribution witnesses reflexivity of the competitor relation.
example (α : Measure (ℝ × ℝ)) [IsFiniteMeasure α] (hα : Integrable Prod.snd α) :
    IsMartingaleCompetitor α α :=
  isMartingaleCompetitor_refl α hα
