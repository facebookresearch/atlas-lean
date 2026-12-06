/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.PACLearning.RiskBridge
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Real.Sqrt

/-! # Generalization bound for sample compression schemes -/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace CSLibExt.MachineLearning.GeneralizationBounds

/-- Mean loss on sample positions outside the selected index sequence. Repeated selected
indices exclude a position only once. The empty validation sample has average zero. -/
noncomputable def sampleCompressionValidationRisk {Z H : Type*} {m k : ℕ}
    (L : H → Z → ℝ) (I : Fin k → Fin m) (S : Fin m → Z) (h : H) : ℝ :=
  let V := {i : Fin m // i ∉ Finset.univ.image I}
  (∑ i : V, L h (S i)) / Fintype.card V

/-- **Generalization bound for sample compression schemes.** A compression map selects an
ordered sequence of `k` sample indices, and reconstruction uses only the selected examples.
For loss in `[0, 1]`, `1 ≤ k`, `2 * k ≤ m`, and `0 < δ < 1`, with probability at least `1 - δ`
over `m` independent draws from `D`, the expected risk is at most the validation risk plus
`sqrt (validation risk * (4 * k * log (m / δ) / m)) + 8 * k * log (m / δ) / m`.
The validation sample consists of the positions not selected by the compression map.
If its risk is zero, the expected risk is at most `8 * k * log (m / δ) / m`.

Joint measurability of the reconstructed loss supplies the probability-space background
for the expected losses and events. A measurable good set allows arbitrary sample-dependent
index selection. No measurability structure on the hypothesis type is needed. The bounded
loss includes `Cslib.MachineLearning.PACLearning.zeroOneLoss` as a special case.

Source: S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
Algorithms*, Cambridge University Press (2014), Theorem 30.2 and Corollary 30.3. -/
theorem_wanted sampleCompression_generalization {Z H : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] {m k : ℕ} (hk : 1 ≤ k) (hm : 2 * k ≤ m)
    (L : H → Z → ℝ) (h01 : ∀ h z, L h z ∈ Set.Icc (0 : ℝ) 1)
    (compress : (Fin m → Z) → (Fin k → Fin m)) (reconstruct : (Fin k → Z) → H)
    (hLR : Measurable fun sz : (Fin k → Z) × Z => L (reconstruct sz.1) sz.2)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ G : Set (Fin m → Z), MeasurableSet G ∧
      (1 - δ ≤ (Measure.pi fun _ : Fin m => D).real G) ∧
      ∀ S ∈ G,
        let I := compress S
        let h := reconstruct (S ∘ I)
        let q := sampleCompressionValidationRisk L I S h
        risk L D h ≤ q + Real.sqrt (q * (4 * (k : ℝ) * Real.log ((m : ℝ) / δ) / m)) +
          8 * (k : ℝ) * Real.log ((m : ℝ) / δ) / m ∧
          (q = 0 → risk L D h ≤ 8 * (k : ℝ) * Real.log ((m : ℝ) / δ) / m)

end CSLibExt.MachineLearning.GeneralizationBounds

end
