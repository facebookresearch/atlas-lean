/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovPathMeasure

/-!
# Translation paths with a two-point initial law

`MathlibExtTest.Probability.MarkovPathMeasure.translation_path_laws` exercises
positive-time marginals, the empty marginal, the initial law, uniqueness, and
conditional expectations of a nonconstant bounded observable at positive and zero lag.

## Source

S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*,
Wiley (1986), Chapter 4, §1, Theorem 1.1, p. 157.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
open MathlibExt.Probability.MarkovSemigroupProjective

namespace MathlibExtTest.Probability.MarkovPathMeasure

private noncomputable def translation (t : NNReal) : Kernel ℝ ℝ :=
  Kernel.deterministic (fun x => x + (t : ℝ)) (by fun_prop)

private instance translation_markov (t : NNReal) : IsMarkovKernel (translation t) := by
  unfold translation
  infer_instance

private theorem translation_zero : translation 0 = Kernel.id := by
  unfold translation
  simp only [NNReal.coe_zero, add_zero]
  rfl

private theorem translation_add (s t : NNReal) :
    translation (s + t) = translation t ∘ₖ translation s := by
  unfold translation
  rw [Kernel.deterministic_comp_deterministic]
  congr 1
  funext x
  simp [add_assoc]

private theorem translation_measurable (A : Set ℝ) (hA : MeasurableSet A) :
    Measurable (fun p : NNReal × ℝ => translation p.1 p.2 A) := by
  have hm : Measurable (fun p : NNReal × ℝ => p.2 + (p.1 : ℝ)) := by fun_prop
  simpa only [translation, Kernel.deterministic_apply, Measure.dirac_apply' _ hA,
    Pi.one_def, Function.comp_def] using
    ((measurable_const : Measurable (fun _ : ℝ => (1 : ℝ≥0∞))).indicator hA).comp hm

private noncomputable def initial : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 2

private instance initial_probability : IsProbabilityMeasure initial := by
  constructor
  simp [initial, add_apply, ENNReal.inv_two_add_inv_two]

private def observable (x : ℝ) : ℝ := max 0 (min 4 x)

private theorem observable_measurable : Measurable observable := by
  unfold observable
  fun_prop

private theorem observable_bound (x : ℝ) : ‖observable x‖ ≤ 4 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  exact max_le (by norm_num) (min_le_left _ _)

/-- `MathlibExtTest.Probability.MarkovPathMeasure.translation_path_laws` specializes
path-measure existence to deterministic translation with two distinct initial atoms. -/
theorem translation_path_laws :
    ∃ P : Measure (NNReal → ℝ),
      IsProbabilityMeasure P ∧
      P.map (fun ω => ω 0) = initial ∧
      P {ω | ω 0 = 0} = (2 : ℝ≥0∞)⁻¹ ∧
      P {ω | ω 0 = 2} = (2 : ℝ≥0∞)⁻¹ ∧
      P.map (fun ω i => ω ((![1, 2] : Fin 2 → NNReal) i)) =
        finiteChainKernel translation 0 (![1, 2] : Fin 2 → NNReal) ∘ₘ initial ∧
      P.map (fun (_ : NNReal → ℝ) (i : Fin 0) => Fin.elim0 i) =
        finiteChainKernel translation 0 (fun i : Fin 0 => Fin.elim0 i) ∘ₘ initial ∧
      P[fun ω => observable (ω 2) | Filtration.piLE (X := fun _ : NNReal => ℝ) 1]
        =ᵐ[P] (fun ω => observable (ω 1 + 1)) ∧
      P[fun ω => observable (ω 1) | Filtration.piLE (X := fun _ : NNReal => ℝ) 1]
        =ᵐ[P] (fun ω => observable (ω 1)) ∧
      (∀ Q : Measure (NNReal → ℝ), IsProbabilityMeasure Q →
        (∀ (n : ℕ) (t : Fin n → NNReal), StrictMono t →
          Q.map (fun ω i => ω (t i)) = finiteChainKernel translation 0 t ∘ₘ initial) →
        Q = P) := by
  obtain ⟨P, hprob, hm, hinit, hce, huniq⟩ :=
    MathlibExt.Probability.MarkovPathMeasure.exists_unique_pathMeasure
      translation translation_zero translation_add translation_measurable initial
  let _ : IsProbabilityMeasure P := hprob
  refine ⟨P, hprob, hinit, ?_, ?_, ?_, ?_, ?_, ?_, huniq⟩
  · change P ((fun ω => ω 0) ⁻¹' ({0} : Set ℝ)) = _
    rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton 0), hinit]
    simp [initial]
  · change P ((fun ω => ω 0) ⁻¹' ({2} : Set ℝ)) = _
    rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton 2), hinit]
    simp [initial]
  · exact hm 2 ![1, 2] (by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i
      norm_num)
  · have heq : (fun (ω : NNReal → ℝ) (i : Fin 0) => ω (Fin.elim0 i)) =
        (fun (_ : NNReal → ℝ) (i : Fin 0) => (Fin.elim0 i : ℝ)) := by
      funext ω i
      exact Fin.elim0 i
    simpa only [heq] using hm 0 (fun i : Fin 0 => Fin.elim0 i)
      (by intro i; exact Fin.elim0 i)
  · have h := hce 1 1 observable observable_measurable ⟨4, observable_bound⟩
    norm_num [translation, Kernel.deterministic_apply,
      integral_dirac' _ _ observable_measurable.stronglyMeasurable] at h
    exact h
  · simpa [translation, Kernel.deterministic_apply, observable_measurable.stronglyMeasurable]
      using hce 1 0 observable observable_measurable ⟨4, observable_bound⟩

end MathlibExtTest.Probability.MarkovPathMeasure
