/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.MultigroupSIRGlobalStability
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Two-group tests for the Guo–Li–Shuai theorem

Both groups transmit to each other, and a symmetric nonconstant trajectory starts inside the
feasible region.
-/

open Filter Topology Matrix
open WantedExt.Biology.Epidemiology.MultigroupSIRGlobalStabilityWanted

private abbrev State := (Fin 2 → ℝ) × (Fin 2 → ℝ)

private noncomputable def mixing : Params (Fin 2) where
  recruit := fun _ => 1
  vacc := fun _ => 0
  deathS := fun _ => 1
  deathI := fun _ => 1
  deathR := fun _ => 1 / 2
  vaccRate := fun _ => 0
  diseaseDeath := fun _ => 0
  recovery := fun _ => 0
  beta := Matrix.of fun _ _ => 1

private lemma mixing_admissible : mixing.Admissible := by
  constructor <;> intros <;> norm_num [mixing]

private lemma mixing_irreducible : mixing.beta.IsIrreducible := by
  refine (Matrix.isIrreducible_iff_exists_pow_pos (fun i j => ?_)).2 (fun i j => ?_)
  · norm_num [mixing]
  · exact ⟨1, one_pos, by norm_num [mixing]⟩

private lemma mixing_supercritical : 1 < mixing.R0 := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ => 1
  have hF : (fun i j => mixing.beta i j * mixing.susceptibleDFE i) = K := by
    ext i j
    norm_num [K, mixing, Params.susceptibleDFE]
  have hV : diagonal (fun i => mixing.deathI i + mixing.diseaseDeath i + mixing.recovery i) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp [mixing]
  unfold Params.R0 MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
  rw [hF, hV, inv_one, mul_one]
  have hρ : ENNReal.ofReal 2 ≤ spectralRadius ℂ (K.map (algebraMap ℝ ℂ)) := by
    refine le_spectralRadius_of_smul_le_mulVec (z := fun _ => 1) (fun _ _ => zero_le_one)
      (fun _ => zero_le_one) ?_ (by norm_num) (fun i => ?_)
    · intro h
      have h0 := congrFun h (0 : Fin 2)
      norm_num at h0
    · norm_num [K, mulVec, dotProduct, Fin.sum_univ_two]
  open scoped Matrix.Norms.Operator in
  have hfin : spectralRadius ℂ (K.map (algebraMap ℝ ℂ)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnNorm _)
  have h := ENNReal.toReal_mono hfin hρ
  norm_num at h
  exact one_lt_two.trans_le h

private noncomputable def endemic : State := (fun _ => 1 / 2, fun _ => 1 / 2)

private lemma endemic_pos (i : Fin 2) : 0 < endemic.1 i ∧ 0 < endemic.2 i := by
  norm_num [endemic]

private lemma endemic_equilibrium : mixing.field endemic = 0 := by
  apply Prod.ext <;> funext i <;> norm_num [mixing, endemic, Params.field, Fin.sum_univ_two]

private lemma endemic_behavior :
    (∀ i, 0 < endemic.1 i ∧ 0 < endemic.2 i) ∧ mixing.field endemic = 0 ∧
    (∀ y : State, (∀ i, 0 < y.1 i ∧ 0 < y.2 i) → mixing.field y = 0 → y = endemic) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → State,
      IsIntegralCurveOn x (fun _ => mixing.field) (Set.Ici 0) →
      mixing.InteriorFeasible (x 0) → dist (x 0) endemic < δ →
      ∀ t, 0 ≤ t → dist (x t) endemic < ε) ∧
    ∀ x : ℝ → State, IsIntegralCurveOn x (fun _ => mixing.field) (Set.Ici 0) →
      mixing.InteriorFeasible (x 0) → Tendsto x atTop (𝓝 endemic) := by
  obtain ⟨e, hepos, heeq, huniq, hstable, hlim⟩ :=
    exists_endemic_globallyStable mixing mixing_admissible mixing_irreducible mixing_supercritical
  have h : endemic = e := huniq endemic endemic_pos endemic_equilibrium
  subst e
  exact ⟨hepos, heeq, huniq, hstable, hlim⟩

private noncomputable def infected (t : ℝ) : ℝ := (2 + Real.exp (-t))⁻¹

private noncomputable def trajectory (t : ℝ) : State :=
  (fun _ => 1 - infected t, fun _ => infected t)

private lemma trajectory_solves :
    IsIntegralCurveOn trajectory (fun _ => mixing.field) (Set.Ici 0) := by
  intro t _
  have hden : 0 < 2 + Real.exp (-t) := by positivity
  have hd : HasDerivAt infected ((1 - infected t) * (2 * infected t) - infected t) t := by
    have h := (((hasDerivAt_id' t).neg.exp).const_add 2).inv hden.ne'
    refine h.congr_deriv ?_
    dsimp [infected]
    field_simp [hden.ne']
    ring
  let v := (1 - infected t) * (2 * infected t) - infected t
  have ht : HasDerivAt trajectory ((fun _ => -v), (fun _ => v)) t :=
    (hasDerivAt_pi.2 fun _ : Fin 2 => hd.const_sub 1).prodMk
      (hasDerivAt_pi.2 fun _ : Fin 2 => hd)
  refine (ht.congr_deriv ?_).hasDerivWithinAt
  apply Prod.ext <;> funext i <;>
    simp [trajectory, Params.field, mixing, v] <;> ring

private lemma trajectory_feasible : mixing.InteriorFeasible (trajectory 0) := by
  intro i
  norm_num [Params.InteriorFeasible, trajectory, infected, mixing, Params.susceptibleDFE,
    min_def]

example : trajectory 0 ≠ endemic ∧ Tendsto trajectory atTop (𝓝 endemic) := by
  refine ⟨fun h => ?_, endemic_behavior.2.2.2.2 trajectory trajectory_solves trajectory_feasible⟩
  have h0 := congrFun (congrArg Prod.snd h) (0 : Fin 2)
  norm_num [trajectory, infected, endemic] at h0

example (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ x : ℝ → State,
    IsIntegralCurveOn x (fun _ => mixing.field) (Set.Ici 0) →
    mixing.InteriorFeasible (x 0) → dist (x 0) endemic < δ →
    ∀ t, 0 ≤ t → dist (x t) endemic < ε :=
  endemic_behavior.2.2.2.1 ε hε
