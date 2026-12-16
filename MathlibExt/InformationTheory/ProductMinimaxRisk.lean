/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Decision.Risk.Basic
public import Mathlib.Probability.Kernel.Composition.KernelLemmas
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Minimax risk of two independent finite experiments

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §28.5, Theorem 28.3, p. 569, gives the tensor-product risk bounds (28.18)
and the additivity conclusion (28.19) for estimating the parameter components. This file proves
the two-factor finite forms with separate action spaces and extended nonnegative losses.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
-/

namespace ProbabilityTheory

open MeasureTheory
open scoped ENNReal

variable {Θ Φ X Y A B : Type*}
  [MeasurableSpace Θ] [MeasurableSpace Φ] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace A] [MeasurableSpace B]
  [Finite Θ] [Finite Φ] [Finite X] [Finite Y] [Finite A] [Finite B]
  [MeasurableSingletonClass Θ] [MeasurableSingletonClass Φ]
  [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
  [MeasurableSingletonClass A] [MeasurableSingletonClass B]
  (l : Θ → A → ℝ≥0∞) (m : Φ → B → ℝ≥0∞)
  (P : Kernel Θ X) (Q : Kernel Φ Y) [IsMarkovKernel P] [IsMarkovKernel Q]

omit [Finite X] [Finite Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
  [IsMarkovKernel P] [IsMarkovKernel Q] in
private lemma avgRisk_add_coordinates (K : Kernel (X × Y) (A × B)) (π : Measure (Θ × Φ)) :
    avgRisk (fun t (a : A × B) ↦ l t.1 a.1 + m t.2 a.2) (P ∥ₖ Q) K π =
      avgRisk (fun t a ↦ l t.1 a.1) (P ∥ₖ Q) K π + avgRisk (fun t a ↦ m t.2 a.2) (P ∥ₖ Q) K π := by
  simp only [avgRisk, lintegral_add_left Measurable.of_discrete]

-- For the first rule draw an independent observation from the second prior predictive law;
-- run the joint rule, keeping only its first decision. Reverse the roles for the other rule.
private lemma marginal_avgRisk_fst (K : Kernel (X × Y) (A × B))
    (μ : Measure Θ) (ν : Measure Φ) :
    avgRisk (fun t a ↦ l t.1 a.1) (P ∥ₖ Q) K (μ.prod ν) =
      avgRisk l P (K.fst ∘ₖ (Kernel.id ×ₖ Kernel.const X (Q ∘ₘ ν))) μ := by
  rw [avgRisk, lintegral_prod _ Measurable.of_discrete.aemeasurable, avgRisk]
  simp only [Kernel.lintegral_comp _ _ _ Measurable.of_discrete,
    Kernel.lintegral_parallelComp _ Measurable.of_discrete,
    Kernel.lintegral_fst _ _ Measurable.of_discrete,
    Kernel.lintegral_prod _ _ _ Measurable.of_discrete,
    Kernel.lintegral_id, Kernel.const_apply,
    Measure.lintegral_bind Q.aemeasurable Measurable.of_discrete.aemeasurable]
  congr 1
  funext θ
  exact lintegral_lintegral_swap Measurable.of_discrete.aemeasurable

private lemma marginal_avgRisk_snd (K : Kernel (X × Y) (A × B))
    (μ : Measure Θ) (ν : Measure Φ) :
    avgRisk (fun t a ↦ m t.2 a.2) (P ∥ₖ Q) K (μ.prod ν) =
      avgRisk m Q (K.snd ∘ₖ (Kernel.const Y (P ∘ₘ μ) ×ₖ Kernel.id)) ν := by
  rw [avgRisk, lintegral_prod_symm _ Measurable.of_discrete.aemeasurable, avgRisk]
  simp only [Kernel.lintegral_comp _ _ _ Measurable.of_discrete,
    Kernel.lintegral_parallelComp_symm _ Measurable.of_discrete,
    Kernel.lintegral_snd _ _ Measurable.of_discrete,
    Kernel.lintegral_prod_symm _ _ _ Measurable.of_discrete, Kernel.lintegral_id,
    Kernel.const_apply,
    Measure.lintegral_bind P.aemeasurable Measurable.of_discrete.aemeasurable]
  congr 1
  funext φ
  exact lintegral_lintegral_swap Measurable.of_discrete.aemeasurable

private lemma sum_bayesRisk_le_product (μ : Measure Θ) (ν : Measure Φ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    bayesRisk l P μ + bayesRisk m Q ν ≤
      bayesRisk (fun t (a : A × B) ↦ l t.1 a.1 + m t.2 a.2) (P ∥ₖ Q) (μ.prod ν) := by
  refine le_iInf₂ fun K hK ↦ ?_
  rw [avgRisk_add_coordinates, marginal_avgRisk_fst, marginal_avgRisk_snd]
  exact add_le_add (bayesRisk_le_avgRisk _ _ _ _) (bayesRisk_le_avgRisk _ _ _ _)

omit [Finite Θ] [Finite Φ] [Finite X] [Finite Y]
  [MeasurableSingletonClass Θ] [MeasurableSingletonClass Φ]
  [MeasurableSingletonClass X] [MeasurableSingletonClass Y] in
private lemma minimaxRisk_parallelComp_le :
    minimaxRisk (fun t (a : A × B) ↦ l t.1 a.1 + m t.2 a.2) (P ∥ₖ Q) ≤
        minimaxRisk l P + minimaxRisk m Q := by
  apply ENNReal.le_iInf₂_add_iInf₂
  intro K hK L hL
  refine iInf₂_le_of_le (K ∥ₖ L) (inferInstance : IsMarkovKernel (K ∥ₖ L)) (iSup_le fun t ↦ ?_)
  rw [Kernel.parallelComp_comp_parallelComp, Kernel.lintegral_parallelComp t Measurable.of_discrete]
  simp only [lintegral_add_left Measurable.of_discrete, lintegral_const, measure_univ, mul_one]
  exact add_le_add (le_iSup (fun θ ↦ ∫⁻ a, l θ a ∂((K ∘ₖ P) θ)) t.1)
    (le_iSup (fun φ ↦ ∫⁻ b, m φ b ∂((L ∘ₖ Q) φ)) t.2)

variable [Nonempty Θ] [Nonempty Φ]

/-- **Minimax bounds for two independent experiments.** On finite discrete spaces, let two
Markov experiments have nonempty parameter spaces and losses in $[0,\infty]$. With independent
observations and the sum of the losses, the joint minimax risk lies between the sum of the
component maximal Bayes risks and the sum of the component minimax risks. All risks allow
randomized decisions, including joint rules that do not factor.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §28.5, Theorem 28.3, p. 569, (28.18), bounds the product minimax risk
between the sums of worst Bayes and minimax risks. Here the two finite experiments have separate
action spaces and extended nonnegative losses.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem finite_product_minimaxRisk_bounds :
    (⨆ μ : ProbabilityMeasure Θ, bayesRisk l P μ) + (⨆ ν : ProbabilityMeasure Φ, bayesRisk m Q ν) ≤
        minimaxRisk (fun t (a : A × B) ↦ l t.1 a.1 + m t.2 a.2) (P ∥ₖ Q) ∧
      minimaxRisk (fun t (a : A × B) ↦ l t.1 a.1 + m t.2 a.2) (P ∥ₖ Q) ≤
        minimaxRisk l P + minimaxRisk m Q := by
  let : Nonempty (ProbabilityMeasure Θ) := ⟨⟨Measure.dirac (Classical.arbitrary Θ), inferInstance⟩⟩
  let : Nonempty (ProbabilityMeasure Φ) := ⟨⟨Measure.dirac (Classical.arbitrary Φ), inferInstance⟩⟩
  refine ⟨ENNReal.iSup_add_iSup_le fun μ ν ↦ ?_, minimaxRisk_parallelComp_le l m P Q⟩
  exact (sum_bayesRisk_le_product l m P Q μ ν).trans (bayesRisk_le_minimaxRisk _ _ _)

/-- **Additivity when the component minimax values equal their maximal Bayes values.**
For two finite discrete Markov experiments with nonempty parameter spaces, finite discrete
action spaces and nonnegative extended losses, suppose each minimax risk equals its supremum of
Bayes risks over probability priors. The minimax risk for independent observations and additive
loss is then the sum of the two individual minimax risks. No maximizing prior needs to be
supplied.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §28.5, Theorem 28.3, p. 569, (28.19), gives additivity under the component
minimax equalities. This two-factor proof uses finite parameter and action spaces, not
necessarily the same, and allows extended nonnegative losses.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem finite_product_minimaxRisk_eq_add
    (hP : minimaxRisk l P = ⨆ μ : ProbabilityMeasure Θ, bayesRisk l P μ)
    (hQ : minimaxRisk m Q = ⨆ ν : ProbabilityMeasure Φ, bayesRisk m Q ν) :
    minimaxRisk (fun t (a : A × B) ↦ l t.1 a.1 + m t.2 a.2) (P ∥ₖ Q) =
      minimaxRisk l P + minimaxRisk m Q := by
  obtain ⟨h, h'⟩ := finite_product_minimaxRisk_bounds l m P Q
  exact le_antisymm h' (hP ▸ hQ ▸ h)

end ProbabilityTheory
