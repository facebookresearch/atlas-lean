/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biophysics.MicrotubuleLength
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests of mean-field microtubule length regulation

The examples use positive rates, a nonzero coupling strength, two nontrivial growing fractions,
and a catastrophe floor active below length `1 / 2`. They exercise global existence and
uniqueness, invariance from a boundary state over a positive time interval, and an interior
stationary state distinct from the boundary state. A dimensional model with the source's practical
shape function shows that the conditions of the unscaled model can be met, and evaluations of its
vector field pin each term: tubulin-limited growth at each end, shrinkage through the critical
length `v_s⁺ ln 2 / λ⁺_{s→g}`, each end's rescue rate, the catastrophe rate at `L₀` and the floor.
-/

namespace DomainsTest.Biology.Biophysics.MicrotubuleLength

open Set Filter
open scoped Topology
open WantedExt.Biology.MicrotubuleLengthWanted

private def parameters : Parameters where
  count := 2
  tubulin := 4
  halfSaturation := 1
  growth := ![1, 2]
  shrink := fun _ => 1
  rescue := fun _ => 1
  catastrophe := ![2, 3]
  minimumCatastrophe := 1
  strength := 2

private def shape (u : ℝ) : ℝ := u - 1

private noncomputable def activation (u : ℝ) : ℝ := 1 - Real.exp (-u)

private theorem modelResult :
    (∀ x₀ ∈ stateSpace parameters, ∃ x : ℝ → ℝ × (Fin 2 → ℝ),
      x 0 = x₀ ∧ IsIntegralCurveOn x (fun _ => field parameters shape activation) (Ici 0) ∧
      ∀ y : ℝ → ℝ × (Fin 2 → ℝ), y 0 = x₀ →
        IsIntegralCurveOn y (fun _ => field parameters shape activation) (Ici 0) →
        EqOn y x (Ici 0)) ∧
    (∀ b : ℝ, 0 ≤ b → ∀ x : ℝ → ℝ × (Fin 2 → ℝ),
      IsIntegralCurveOn x (fun _ => field parameters shape activation) (Icc 0 b) →
      x 0 ∈ closure (stateSpace parameters) →
        ∀ t ∈ Icc 0 b, x t ∈ closure (stateSpace parameters)) ∧
    (∃! x : ℝ × (Fin 2 → ℝ), x ∈ stateSpace parameters ∧
      field parameters shape activation x = 0) :=
  exists_unique_global_solution_and_equilibrium parameters shape activation
    (by norm_num [parameters]) (by norm_num [parameters]) (by norm_num [parameters])
    (by norm_num [parameters, Fin.forall_fin_two]) (by intro i; norm_num [parameters])
    (by intro i; norm_num [parameters]) rfl (by norm_num [parameters])
    (by norm_num [parameters, Fin.forall_fin_two]) (by norm_num [parameters])
    (continuous_id.sub continuous_const).continuousOn
    (by intro a _ b _ hab; exact sub_le_sub_right hab 1)
    (by norm_num [shape]) (by norm_num [shape])
    (by
      change HasDerivAt (fun u : ℝ => u - 1) 1 1
      simpa only [id_eq] using (hasDerivAt_id (1 : ℝ)).sub_const 1)
    ((contDiff_id.sub contDiff_const : ContDiff ℝ 1 shape).locallyLipschitz.locallyLipschitzOn)
    ((contDiff_const.sub (Real.contDiff_exp.comp contDiff_id.neg) :
      ContDiff ℝ 1 activation).contDiffOn)
    (by
      intro a _ b _ hab
      have he := Real.exp_lt_exp.mpr (neg_lt_neg hab)
      dsimp [activation]
      linarith)
    (by
      intro u hu
      have he : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
      have hp := Real.exp_pos (-u)
      exact ⟨sub_nonneg.mpr he, by dsimp [activation]; linarith⟩)
    (by simp [activation])
    (by
      have he : Tendsto (fun u : ℝ => Real.exp (-u)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      change Tendsto (fun u : ℝ => 1 - Real.exp (-u)) atTop (𝓝 1)
      simpa only [sub_zero] using tendsto_const_nhds.sub he)

example : ∃ x : ℝ → ℝ × (Fin 2 → ℝ),
    x 0 = (1, fun _ => 1 / 2) ∧
    IsIntegralCurveOn x (fun _ => field parameters shape activation) (Ici 0) ∧
    ∀ y : ℝ → ℝ × (Fin 2 → ℝ), y 0 = (1, fun _ => 1 / 2) →
      IsIntegralCurveOn y (fun _ => field parameters shape activation) (Ici 0) →
      EqOn y x (Ici 0) := by
  apply modelResult.1
  norm_num [stateSpace, parameters]

example (x : ℝ → ℝ × (Fin 2 → ℝ))
    (hx : IsIntegralCurveOn x (fun _ => field parameters shape activation) (Icc 0 1))
    (hx₀ : x 0 = (2, ![1, 0])) : ∀ t ∈ Icc (0 : ℝ) 1,
      x t ∈ closure (stateSpace parameters) := by
  apply modelResult.2.1 1 (by norm_num) x hx
  rw [hx₀]
  have hi : (2, ![1, 0]) ∈ closure (stateSpace parameters) := by
    have hbox : stateSpace parameters = Ioo (0 : ℝ) 2 ×ˢ
        Set.pi Set.univ (fun _ : Fin 2 => Ioo (0 : ℝ) 1) := by
      ext y
      norm_num [stateSpace, parameters]
    rw [hbox, closure_prod_eq, closure_pi_set, closure_Ioo (by norm_num : (0 : ℝ) ≠ 2),
      closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    simp only [mem_prod, mem_Icc, Set.mem_pi, mem_univ, forall_true_left]
    norm_num
  exact hi

example : ∃ x : ℝ × (Fin 2 → ℝ), x ∈ stateSpace parameters ∧
    field parameters shape activation x = 0 ∧ x ≠ (2, ![1, 0]) := by
  obtain ⟨x, hx, _⟩ := modelResult.2.2
  refine ⟨x, hx.1, hx.2, ?_⟩
  intro he
  have hl := hx.1.1.2
  rw [he] at hl
  norm_num [parameters] at hl

example (x y : ℝ × (Fin 2 → ℝ)) (hx : x ∈ stateSpace parameters)
    (hy : y ∈ stateSpace parameters) (hFx : field parameters shape activation x = 0)
    (hFy : field parameters shape activation y = 0) : x = y :=
  modelResult.2.2.unique ⟨hx, hFx⟩ ⟨hy, hFy⟩

example : (field parameters shape activation (1 / 4, ![1 / 2, 1 / 2])).2 0 = 0 := by
  norm_num [field, parameters, shape]

example : (field parameters shape activation (1 / 4, ![1 / 2, 1 / 2])).2 1 = -1 / 4 := by
  norm_num [field, parameters, shape]

example : (field parameters shape activation (1, ![1, 1])).1 = 2 := by
  norm_num [field, parameters]

-- A dimensional model with the source's practical shape `φ(u) = u - 1`, an exponential active
-- proportion, and a minus-end catastrophe rate that drops to the floor at short lengths.
private noncomputable def dimensionalModel : DimensionalModel where
  count := 20
  tubulin := 1000
  halfSaturation := 10
  growth := ![9, 9 / 8]
  shrink := ![6, 7 / 2]
  rescue := ![2, 1]
  catastrophe := ![1 / 2, 1 / 4]
  minimumCatastrophe := 1 / 10
  strength := 1 / 200
  characteristicLength := 35
  shape := shape
  activeProportion := activation
  characteristicLength_pos := by norm_num
  minimumCatastrophe_pos := by norm_num
  minimumCatastrophe_lt := by norm_num [Fin.forall_fin_two]
  strength_nonneg := by norm_num
  shape_continuousOn := (continuous_id.sub continuous_const).continuousOn
  shape_monotoneOn := by
    intro a _ b _ hab
    exact sub_le_sub_right hab 1
  shape_zero := by norm_num [shape]
  shape_one := by norm_num [shape]
  shape_hasDerivAt := by
    change HasDerivAt (fun u : ℝ => u - 1) 1 1
    simpa only [id_eq] using (hasDerivAt_id (1 : ℝ)).sub_const 1
  activeProportion_contDiffOn :=
    (contDiff_const.sub (Real.contDiff_exp.comp contDiff_id.neg) :
      ContDiff ℝ 1 activation).contDiffOn
  activeProportion_strictMonoOn := by
    intro a _ b _ hab
    have he := Real.exp_lt_exp.mpr (neg_lt_neg hab)
    dsimp [activation]
    linarith
  activeProportion_mem := by
    intro u hu
    have he : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
    have hp := Real.exp_pos (-u)
    exact ⟨sub_nonneg.mpr he, by dsimp [activation]; linarith⟩
  activeProportion_zero := by simp [activation]
  activeProportion_tendsto := by
    have he : Tendsto (fun u : ℝ => Real.exp (-u)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    change Tendsto (fun u : ℝ => 1 - Real.exp (-u)) atTop (𝓝 1)
    simpa only [sub_zero] using tendsto_const_nhds.sub he

-- At zero length nothing shrinks, since `ψ(0) = 0`.
example : (dimensionalModel.vectorField (0, ![0, 0])).1 = 0 := by
  norm_num [DimensionalModel.vectorField, dimensionalModel, activation]

-- At the characteristic length the plus-end catastrophe rate is `λ⁺_{g→s} = 1/2`.
example : (dimensionalModel.vectorField (35, ![1, 1])).2 0 = -1 / 2 := by
  norm_num [DimensionalModel.vectorField, dimensionalModel, shape, max_def]

-- At zero length the minus-end rate `1/4 - 7/40` is below the floor `1/10`, which applies.
example : (dimensionalModel.vectorField (0, ![1, 1])).2 1 = -1 / 10 := by
  norm_num [DimensionalModel.vectorField, dimensionalModel, shape, max_def]

-- With both ends growing nothing shrinks, and growth is limited by the free tubulin
-- `T_tot - N L = 1000 - 20 * 45 = 100` against `F_{1/2} = 10`: `(9 + 9 / 8) * 100 / 110`.
example : (dimensionalModel.vectorField (45, ![1, 1])).1 = 405 / 44 := by
  norm_num [DimensionalModel.vectorField, dimensionalModel]

-- At zero length with only the plus end growing, growth is `v_g⁺ T_tot / (F_{1/2} + T_tot)`.
example : (dimensionalModel.vectorField (0, ![1, 0])).1 = 900 / 101 := by
  norm_num [DimensionalModel.vectorField, dimensionalModel, activation]

-- With both ends shrinking, the length shrinks at `(v_s⁺ + v_s⁻) ψ(L / L_crit)`, where
-- `L_crit = v_s⁺ ln 2 / λ⁺_{s→g} = 6 ln 2 / 2`.
example : (dimensionalModel.vectorField (12, ![0, 0])).1 =
    -(19 / 2) * activation (12 / (6 * Real.log 2 / 2)) := by
  norm_num [DimensionalModel.vectorField, dimensionalModel, max_def]

-- With both ends shrinking, each end rescues at its own rate: `λ⁺_{s→g} = 2`, `λ⁻_{s→g} = 1`.
example : (dimensionalModel.vectorField (0, ![0, 0])).2 0 = 2 := by
  norm_num [DimensionalModel.vectorField, dimensionalModel]

example : (dimensionalModel.vectorField (0, ![0, 0])).2 1 = 1 := by
  norm_num [DimensionalModel.vectorField, dimensionalModel]

end DomainsTest.Biology.Biophysics.MicrotubuleLength
