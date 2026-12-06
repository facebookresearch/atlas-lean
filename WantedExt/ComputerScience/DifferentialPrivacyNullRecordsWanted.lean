/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Privacy.Basic

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Cslib.Crypto.Privacy

/-- Padded databases are add/remove neighbours when exactly one slot changes, that slot is
null (`none`) in one database, and every other slot agrees. Ordinary records are `some u`. -/
def addRemoveSlotAdj {U : Type*} {n : ℕ} (S T : Fin n → Option U) : Prop :=
  ∃ i, S i ≠ T i ∧ (S i = none ∨ T i = none) ∧ ∀ j, j ≠ i → S j = T j

/-- **Replace-one privacy implies add/remove privacy with null records.** For any record type
`U`, slot count `n`, nonnegative `ε`, and `δ : ℝ≥0∞`, a mechanism on `Fin n → Option U` that is
`(ε, δ)`-differentially private for `hammingAdj` is private for `addRemoveSlotAdj` with the same
parameters. The output space is measurable; the privacy inequality is for every measurable
event. The input accepts null records as `none`, distinct from every `some u`. This concerns
fixed slots; passing to unordered record collections requires an additional alignment or
slot-symmetry argument. The implication holds for arbitrary output measures.

Source: Thomas Steinke, *Composition of Differential Privacy & Privacy Amplification by
Subsampling*, in *Differential Privacy in Artificial Intelligence: From Theory to Practice*
(2025), §3.6.2; also arXiv:2210.00597v4, §6.2. -/
public theorem_wanted DifferentiallyPrivate.replace_one_to_add_remove {U Ω : Type*}
    [MeasurableSpace Ω] {n : ℕ} {M : (Fin n → Option U) → Measure Ω} {ε : ℝ} {δ : ℝ≥0∞}
    (hε : 0 ≤ ε) (h : DifferentiallyPrivate hammingAdj M ε δ) :
    DifferentiallyPrivate addRemoveSlotAdj M ε δ

end Cslib.Crypto.Privacy
