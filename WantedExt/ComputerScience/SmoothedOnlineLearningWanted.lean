/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.OnlineClassification
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Smoothed adversaries in online learning

The finite-horizon protocol uses measurable history-dependent instance distributions and
labelling rules. Regret uses the online classification convention, including its zero comparator
for an empty hypothesis class. Decreasing the positive smoothing parameter relaxes the
restriction (`isSmooth_mono`). The informal approach to fully adversarial learning as the
parameter tends to zero is contextual: no convergence theorem is asserted, and the base
measure's null sets remain null under every smooth distribution.
-/

@[expose] public section

namespace Cslib.MachineLearning.SmoothedOnlineLearning

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- A probability distribution dominated eventwise by the base probability measure divided by
the smoothing parameter. The protocol restricts the parameter to `(0, 1]`. -/
def IsSmooth {X : Type*} [MeasurableSpace X] (μ : Measure X) (σ : ℝ≥0)
    (D : Measure X) : Prop :=
  IsProbabilityMeasure μ ∧ IsProbabilityMeasure D ∧
    ∀ E : Set X, MeasurableSet E → D E ≤ μ E / (σ : ℝ≥0∞)

/-- Lowering the smoothing parameter relaxes the distribution restriction. -/
theorem isSmooth_mono {X : Type*} [MeasurableSpace X] {μ D : Measure X}
    {σ τ : ℝ≥0} (hτσ : τ ≤ σ) (hD : IsSmooth μ σ D) : IsSmooth μ τ D := by
  refine ⟨hD.1, hD.2.1, fun E hE => (hD.2.2 E hE).trans ?_⟩
  exact ENNReal.div_le_div_left (ENNReal.coe_le_coe.mpr hτσ) (μ E)

/-- The labelled examples strictly before round `t`, indexed by their round numbers. -/
def history {X : Type*} {T : ℕ} (t : Fin T) (S : Fin T → X × Bool) :
    Fin t.val → X × Bool :=
  fun i => S ⟨i.val, lt_trans i.isLt t.isLt⟩

/-- Conditional instance sampling given the labelled past, followed by the chosen labelling
rule. The integral identity specifies the conditional law on every measurable history event. -/
def IsPlay {X : Type*} [MeasurableSpace X] {T : ℕ}
    (D : (t : Fin T) → Kernel (Fin t.val → X × Bool) X)
    (label : (t : Fin T) → (Fin t.val → X × Bool) → X → Bool)
    (P : Measure (Fin T → X × Bool)) : Prop :=
  (∀ (t : Fin T) (B : Set (Fin t.val → X × Bool)), MeasurableSet B →
    ∀ E : Set X, MeasurableSet E →
      P {S | history t S ∈ B ∧ (S t).1 ∈ E} =
        ∫⁻ S in {S | history t S ∈ B}, D t (history t S) E ∂P) ∧
    ∀ᵐ S ∂P, ∀ t : Fin T, (S t).2 = label t (history t S) (S t).1

/-- **Smoothed online learning.** For a fixed probability base `μ` and `0 < σ ≤ 1`, an
adversary chooses a `σ`-smooth distribution and a labelling rule at each round, measurably
depending on the labelled history. A joint probability law samples the next instance from this
conditional distribution and assigns the chosen label. The learner `A` observes the current
instance and predicts before its label is revealed, using only earlier labelled examples.
The returned real number is its expected regret against the best fixed hypothesis of `H` on
the realized sequence, using `OnlineClassification.regret`. If `σ = 1`, the instance joint law
is the product of `T` copies of `μ`; the labels may still depend on history.

This finite-horizon protocol definition specifies no regret bound or particular learner.
Measurability of each round's prediction and of realized regret is required explicitly, so an
arbitrary hypothesis class need not have a measurable comparator automatically. No finiteness
restriction is imposed on `H`; the prerequisite's zero comparator for an empty class is retained.
Realized regret is bounded in absolute value by `T`, and the result records its integrability.

Source: N. Haghtalab, T. Roughgarden and A. Shetty,
*Smoothed Analysis of Online and Differentially Private Learning*, NeurIPS 2020,
arXiv:2006.10129, Section 2 (uniform base measure).

Source: A. Block, Y. Dagan, N. Golowich and A. Rakhlin,
*Smoothed Online Learning is as Easy as Statistical Learning*, COLT 2022,
arXiv:2202.04690. -/
def_wanted smoothedOnlineLearning {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (σ : ℝ≥0)
    (hσ_pos : 0 < σ) (hσ_le_one : σ ≤ 1) (T : ℕ)
    (A : List (X × Bool) → X → unitInterval) (H : Set (X → Bool))
    (hA : ∀ t : Fin T, Measurable
      (fun p : (Fin t.val → X × Bool) × X => A (List.ofFn p.1) p.2))
    (hregret : Measurable
      (fun S : Fin T → X × Bool => OnlineClassification.regret A H (List.ofFn S)))
    (D : (t : Fin T) → Kernel (Fin t.val → X × Bool) X)
    (hD : ∀ (t : Fin T) (s : Fin t.val → X × Bool), IsSmooth μ σ (D t s))
    (label : (t : Fin T) → (Fin t.val → X × Bool) → X → Bool)
    (hlabel : ∀ t : Fin T, Measurable (Function.uncurry (label t))) :
    {result : Measure (Fin T → X × Bool) × ℝ //
      IsProbabilityMeasure result.1 ∧ IsPlay D label result.1 ∧
        (σ = 1 → Measure.map (fun S t => (S t).1) result.1 =
          Measure.pi (fun _ : Fin T => μ)) ∧
        Integrable (fun S => OnlineClassification.regret A H (List.ofFn S)) result.1 ∧
        result.2 = ∫ S, OnlineClassification.regret A H (List.ofFn S) ∂result.1}

end Cslib.MachineLearning.SmoothedOnlineLearning
