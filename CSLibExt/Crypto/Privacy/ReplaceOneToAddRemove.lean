/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Privacy.Basic

/-!
# From replace-one to add/remove differential privacy with a null record

A padded database of `n` slots over a record type `U` is a map `S : Fin n → Option U`, in which
`none` is a null record that is not a record of `U`; the database holds the records in its other
slots. Two padded databases are add/remove neighbours (`addRemoveAdj`) when they differ in exactly
one slot and that slot holds `none` in one of them.

Add/remove neighbours differ in at most one slot, so they are neighbouring row databases
(`hammingAdj`). Hence a mechanism on padded databases that is `(ε, δ)`-differentially private for
`hammingAdj` is `(ε, δ)`-differentially private for `addRemoveAdj`, with the same `ε` and `δ`
(`DifferentiallyPrivate.replace_one_to_add_remove`). The conversion in the other direction, from
add/remove adjacency of histograms to replace-one adjacency of rows, is
`DifferentiallyPrivate.add_remove_to_replace_one`.

## References

* Thomas Steinke, *Composition of Differential Privacy & Privacy Amplification by Subsampling*,
  arXiv:2210.00597v4, 2022, §6.2: a removal or an addition is simulated by replacing the record
  with a null value, so differential privacy with respect to replacement entails differential
  privacy with respect to addition or removal with the same parameters, unless the semantics of the
  algorithm forbids null values.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Cslib.Crypto.Privacy

/-- **Add/remove neighbours with a null record.** Two padded databases `S S' : Fin n → Option U`,
in which `none` is a null record, are add/remove neighbours when they differ in exactly one slot and
that slot holds `none` in one of them: there is a slot `i` with `S i ≠ S' i` and
`S i = none ∨ S' i = none`, and `S j = S' j` for every slot `j ≠ i`.

Source: Thomas Steinke, *Composition of Differential Privacy & Privacy Amplification by
Subsampling*, arXiv:2210.00597v4 (2022), §6.2, which simulates the removal or addition of a record
by replacing it with a null value ⊥. -/
def addRemoveAdj {U : Type*} {n : ℕ} (S S' : Fin n → Option U) : Prop :=
  ∃ i, S i ≠ S' i ∧ (S i = none ∨ S' i = none) ∧ ∀ j, j ≠ i → S j = S' j

-- Add/remove neighbours differ in at most one slot, so they are neighbouring row databases.
theorem addRemoveAdj.hammingAdj {U : Type*} {n : ℕ} {S S' : Fin n → Option U}
    (h : addRemoveAdj S S') : hammingAdj S S' :=
  let ⟨i, _, _, hi⟩ := h
  Or.inr ⟨i, hi⟩

/-- **Replace-one differential privacy implies add/remove differential privacy with a null record.**
Let `U` be any type of records, `n` any number of slots, `ε` any real number and `δ : ℝ≥0∞`, and
let padded databases `S : Fin n → Option U` use `none` as a null record. If a mechanism `M`,
sending each padded database to a measure on a measurable space `Ω`, is `(ε, δ)`-differentially
private for neighbouring row databases (`hammingAdj`: they differ in at most one slot), then `M`
is `(ε, δ)`-differentially private for add/remove neighbours (`addRemoveAdj`: they differ in
exactly one slot, which holds `none` in one of them), with the same `ε` and `δ`. The inequality
is for every measurable event, and the measures need not be probability measures.

Source: Thomas Steinke, *Composition of Differential Privacy & Privacy Amplification by
Subsampling*, arXiv:2210.00597v4 (2022), §6.2: a removal or an addition is simulated by replacing
the record with a null value, so differential privacy with respect to replacement entails it with
respect to addition or removal with the same parameters, unless the semantics of the algorithm
forbids null values. -/
theorem DifferentiallyPrivate.replace_one_to_add_remove {U Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {M : (Fin n → Option U) → Measure Ω} {ε : ℝ} {δ : ℝ≥0∞}
    (h : DifferentiallyPrivate hammingAdj M ε δ) : DifferentiallyPrivate addRemoveAdj M ε δ :=
  fun _ _ hST ↦ h hST.hammingAdj

end Cslib.Crypto.Privacy
