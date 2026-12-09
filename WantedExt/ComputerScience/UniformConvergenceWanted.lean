/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.GeneralizationBounds.FiniteClass
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

namespace Cslib.MachineLearning.PACLearning

open MeasureTheory
open CSLibExt.MachineLearning.GeneralizationBounds (empiricalRisk risk)

/-- Specifications for representative samples and uniform convergence: `isRepresentative`
holds exactly when every hypothesis has integrable loss under `D` and absolute
empirical/expected risk deviation at most `ε`; `isUniformConvergenceBound` holds exactly
when, for all `ε, δ ∈ (0, 1)`, every probability law, and every positive sample size above
the threshold, the representative event is measurable and has i.i.d. product probability at
least `1 - δ`; `hasUniformConvergence` holds exactly when such a bound exists. -/
structure UniformConvergenceData {Z H : Type*} [MeasurableSpace Z] (L : H → Z → ℝ) where
  isRepresentative : ∀ (D : Measure Z) [IsProbabilityMeasure D],
    ∀ (m : ℕ) [NeZero m], (Fin m → Z) → ℝ → Prop
  isUniformConvergenceBound :
    ((Set.Ioo (0 : ℝ) 1) → (Set.Ioo (0 : ℝ) 1) → ℕ) → Prop
  hasUniformConvergence : Prop
  isRepresentative_iff : ∀ (D : Measure Z) [IsProbabilityMeasure D],
    ∀ (m : ℕ) [NeZero m] (S : Fin m → Z) (ε : ℝ),
      isRepresentative D m S ε ↔
        ∀ h : H, Integrable (L h) D ∧ |empiricalRisk L S h - risk L D h| ≤ ε
  isUniformConvergenceBound_iff :
    ∀ N : (Set.Ioo (0 : ℝ) 1) → (Set.Ioo (0 : ℝ) 1) → ℕ,
      isUniformConvergenceBound N ↔
        ∀ ε δ : Set.Ioo (0 : ℝ) 1,
          ∀ (D : Measure Z) [IsProbabilityMeasure D],
            ∀ (m : ℕ) [NeZero m], N ε δ ≤ m →
              MeasurableSet {S : Fin m → Z | isRepresentative D m S ε} ∧
                1 - (δ : ℝ) ≤ (Measure.pi fun _ : Fin m => D).real
                  {S : Fin m → Z | isRepresentative D m S ε}
  hasUniformConvergence_iff : hasUniformConvergence ↔
    ∃ N : (Set.Ioo (0 : ℝ) 1) → (Set.Ioo (0 : ℝ) 1) → ℕ, isUniformConvergenceBound N

/-- **Representative samples and the uniform convergence property.** Supply predicates with
the specifications in `UniformConvergenceData`: a sample of size `m ≥ 1` is `ε`-representative
when, for every hypothesis, the loss is integrable under `D` and the absolute
empirical/expected risk deviation is at most `ε`; a complexity function on `(0,1)²` works
uniformly over all probability distributions and all positive sample sizes above its
threshold, with probability at least `1 - δ` under the i.i.d. product law. The class has
uniform convergence exactly when such a function exists.

The uniform bound is written pointwise over `H`, avoiding conventions for a real supremum of
an empty or unbounded class. Expected losses must be integrable so that `risk` denotes a finite
expectation. The representative event is required to be measurable; no finiteness or
countability assumption on `H` is imposed. There is no inner-probability reading.

Source: S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
Algorithms*, Cambridge University Press (2014), Definitions 4.1 and 4.3.
https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf -/
def_wanted uniformConvergenceData {Z H : Type*} [MeasurableSpace Z] (L : H → Z → ℝ) :
    UniformConvergenceData L

end Cslib.MachineLearning.PACLearning
