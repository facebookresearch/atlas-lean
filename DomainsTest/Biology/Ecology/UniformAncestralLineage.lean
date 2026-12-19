/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Ecology.UniformAncestralLineage

/-! # Tests for the uniform ancestral lineage law -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open WantedExt.Biology.UniformAncestralLineageWanted
open MathlibExt.Probability.PoissonPointProcess

private noncomputable def offspring : Measure ℕ :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 1 + Measure.dirac 2)

private instance offspringProbability : IsProbabilityMeasure offspring := by
  constructor
  rw [show offspring univ = (2 : ℝ≥0∞)⁻¹ * 2 by
    simp [offspring, smul_apply, mul_two]]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private noncomputable abbrev P := noiseLaw 1 offspring

private noncomputable abbrev F (t : ℝ) := MathlibExt.Probability.pgf (population t) P

private noncomputable abbrev H :=
  (cond P {u | 1 ≤ population 1 u}).bind (uniformLineageLaw 1)

example (hfinite : ∀ᵐ u ∂P, (bornBy 1 u).Finite) :
    Measurable (uniformLineageLaw 1) ∧ Measurable (population (1 / 2)) ∧
      (∀ᵐ u ∂P, population 0 u = 1) ∧ 0 < 1 - F 1 0 ∧
      P.real {u | 1 ≤ population 1 u} = 1 - F 1 0 := by
  obtain ⟨hlaw, hpop, hinit, hpos, hsurv, _⟩ :=
    uniform_ancestral_lineage_law 1 offspring 1 zero_lt_one zero_le_one hfinite
  exact ⟨hlaw, hpop (1 / 2) (by norm_num), hinit, hpos, hsurv⟩

example (hfinite : ∀ᵐ u ∂P, (bornBy 1 u).Finite) :
    IsProbabilityMeasure H ∧ IsProbabilityMeasure (mixingLaw F 1) ∧
      DifferentiableAt ℝ (F 1) (1 / 2) ∧ 0 < deriv (F 1) (1 / 2) := by
  obtain ⟨_, _, _, _, _, hH, hmix, hderiv, _⟩ :=
    uniform_ancestral_lineage_law 1 offspring 1 zero_lt_one zero_le_one hfinite
  exact ⟨hH, hmix, hderiv (1 / 2) (by norm_num)⟩

example (hfinite : ∀ᵐ u ∂P, (bornBy 1 u).Finite) (sizes : Fin 0 → ℕ) :
    Measure.map (fun h : Lineage => fun i : Fin 0 => (eventAt h i.val).1)
      (H.restrict {h | h.1 = 0 ∧ ∀ i : Fin 0, (eventAt h i.val).2 = sizes i}) =
    jointTimeLaw 1 offspring F 1 0 sizes := by
  obtain ⟨_, _, _, _, _, _, _, _, hjoint, _⟩ :=
    uniform_ancestral_lineage_law 1 offspring 1 zero_lt_one zero_le_one hfinite
  exact hjoint 0 sizes (fun i => Fin.elim0 i)

example (hfinite : ∀ᵐ u ∂P, (bornBy 1 u).Finite) :
    Measure.map (fun h : Lineage => fun i : Fin 1 => (eventAt h i.val).1)
      (H.restrict {h | h.1 = 1 ∧ ∀ i : Fin 1, (eventAt h i.val).2 = 2}) =
      jointTimeLaw 1 offspring F 1 1 (fun _ => 2) ∧
    H {h | ∃ i : Fin h.1, (h.2 i).2 = 0} = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, hjoint, hzero, _⟩ :=
    uniform_ancestral_lineage_law 1 offspring 1 zero_lt_one zero_le_one hfinite
  exact ⟨hjoint 1 (fun _ => 2) (fun _ => by decide), hzero⟩

example (hfinite : ∀ᵐ u ∂P, (bornBy 1 u).Finite) :
    ∃ Q : ℝ → Measure (Measure ReproductionEvent), Measurable Q ∧
      Measure.map (fun h : Lineage => countingMeasure h.2) H = (mixingLaw F 1).bind Q ∧
      ∃ hi : IsFiniteMeasure (markedIntensity 1 offspring F 1 (1 / 2)),
        letI := hi
        Q (1 / 2) = poissonPointProcess (markedIntensity 1 offspring F 1 (1 / 2)) ∧
        Measure.map (fun η : Measure ReproductionEvent => fun i : Fin 2 =>
          η.restrict {e | e.2 = i.val + 1}) (Q (1 / 2)) =
        Measure.pi (fun i : Fin 2 => poissonPointProcess
          ((markedIntensity 1 offspring F 1 (1 / 2)).restrict {e | e.2 = i.val + 1})) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, Q, hQ, hpp, hmix⟩ :=
    uniform_ancestral_lineage_law 1 offspring 1 zero_lt_one zero_le_one hfinite
  obtain ⟨hfin, heq, hrestr⟩ := hpp (1 / 2) (by norm_num)
  refine ⟨Q, hQ, hmix, hfin, heq, hrestr 2 (fun i => i.val + 1) ?_ (fun i => by omega)⟩
  intro i j hij
  exact Fin.ext (Nat.add_right_cancel hij)
