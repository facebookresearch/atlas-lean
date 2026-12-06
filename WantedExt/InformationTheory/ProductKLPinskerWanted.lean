/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Constructions.Pi
public import MathlibExt.InformationTheory.FiniteEntropy
public import MathlibExt.InformationTheory.Pinsker
public import MathlibExt.Probability.TotalVariationDistance

public section

open MeasureTheory
open MathlibExt.Probability.TotalVariationDistance
open scoped ENNReal

namespace InformationTheory

universe u v

/-- **Tensorization of KL divergence and product Pinsker bounds.** For finite families of
PMFs on finite alphabets, coordinatewise support inclusion implies that product KL divergence
is the sum of coordinate divergences and statistical distance is at most the square root of
half that sum. For `n` repetitions of one pair of laws, the divergence is `n` times the
one-coordinate divergence, with the corresponding square-root distance bound.

Divergences use natural logarithms (nats). Statistical distance is the supremum of absolute
differences of event probabilities, equivalently half the finite-alphabet L1 distance.
Measurable singletons express the discrete finite-alphabet setting. Support inclusion makes
all divergences finite, so `toReal` loses no information. Shared zero entries and empty
products, including `n = 0`, are allowed.

Sources: T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed.,
Wiley-Interscience, 2006, Theorem 2.5.3 and equation (2.67), specialized to products;
A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, 2009,
Section 2.3, Lemma 2.5 (Pinsker's inequality). -/
theorem_wanted klDivPiEqSumAndTVLe :
    (∀ {ι : Type u} [Fintype ι] {X : ι → Type v} [∀ i, Finite (X i)]
      [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
      (p q : ∀ i, PMF (X i)) (h_support : ∀ i, (p i).support ⊆ (q i).support),
      let P := Measure.pi (fun i ↦ (p i).toMeasure)
      let Q := Measure.pi (fun i ↦ (q i).toMeasure)
      let D := ∑ i, (klDiv (p i).toMeasure (q i).toMeasure).toReal
      (klDiv P Q).toReal = D ∧ totalVariationDist P Q ≤ Real.sqrt (D / 2)) ∧
    (∀ {α : Type v} [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
      (n : ℕ) (p q : PMF α) (h_support : p.support ⊆ q.support),
      let P := Measure.pi (fun _ : Fin n ↦ p.toMeasure)
      let Q := Measure.pi (fun _ : Fin n ↦ q.toMeasure)
      let D := (n : ℝ) * (klDiv p.toMeasure q.toMeasure).toReal
      (klDiv P Q).toReal = D ∧ totalVariationDist P Q ≤ Real.sqrt (D / 2))

end InformationTheory
