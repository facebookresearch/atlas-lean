/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.LinearAlgebra.FlowsheetObservability
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

open MeasureTheory
open scoped Matrix

namespace WantedExt.Probability.HistoryMatchingNullspace

/-- **Nullspace ambiguity in history matching.** Three unit-volume reservoir cells with
positive concentrations `x = (x₁, x₂, x₃)`, deterministic well map `Gx = (x₁ + x₂, x₂ + x₃)`
(`hG`) and total inventory `ℓ(x) = x₁ + x₂ + x₃` (`hl`). The kernel of `G` is spanned by
`(1, -1, 1)`, on which `ℓ` is nonzero, so the inventory is not determined by the well data:
the positive fields `(1, 1, 1)` and `(3/2, 1/2, 3/2)` give the same data `(2, 2)` but totals
`3` and `7/2`. In contrast `x₁ - x₃` (`hd`), which vanishes on the kernel, is determined as
the difference of the two observations in the noiseless model. The two displayed fields
induce identical observation laws after adding any fixed, parameter-independent Borel
probability noise law, so the inventory remains statistically unidentified. The
difference-of-observations reconstruction is stated as a noiseless identity.

Noise laws are Borel probability measures on `Fin 2 → ℝ`; measurability is via the product
Borel structure, which the page leaves implicit.

Source: J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, edition 6
(version 6.11), Appendix A.4.2, the kernel of a matrix, https://www.jirka.org/diffyqs/. -/
public theorem_wanted historyMatchingNullspaceAmbiguity
    (G : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
    (l d : (Fin 3 → ℝ) →ₗ[ℝ] ℝ)
    (hG : ∀ x, G x = ![x 0 + x 1, x 1 + x 2])
    (hl : ∀ x, l x = x 0 + x 1 + x 2)
    (hd : ∀ x, d x = x 0 - x 2) :
    LinearMap.ker G = Submodule.span ℝ {![1, -1, 1]} ∧
    l ![1, -1, 1] ≠ 0 ∧
    ¬ LinearMap.ker G ≤ LinearMap.ker l ∧
    G ![1, 1, 1] = ![2, 2] ∧
    G ![3/2, 1/2, 3/2] = ![2, 2] ∧
    l ![1, 1, 1] = 3 ∧
    l ![3/2, 1/2, 3/2] = 7/2 ∧
    (∀ i, 0 < (![1, 1, 1] : Fin 3 → ℝ) i) ∧
    (∀ i, 0 < (![3/2, 1/2, 3/2] : Fin 3 → ℝ) i) ∧
    (∃ x y : Fin 3 → ℝ, (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧
      G x = G y ∧ l x ≠ l y) ∧
    LinearMap.ker G ≤ LinearMap.ker d ∧
    (∀ x, d x = (G x) 0 - (G x) 1) ∧
    (∀ x y, G x = G y → d x = d y) ∧
    ∀ (μ : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ],
      MeasureTheory.Measure.map (fun e => G ![1, 1, 1] + e) μ =
        MeasureTheory.Measure.map (fun e => G ![3/2, 1/2, 3/2] + e) μ

end WantedExt.Probability.HistoryMatchingNullspace
