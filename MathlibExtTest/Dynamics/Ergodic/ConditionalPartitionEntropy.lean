/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.Ergodic.ConditionalPartitionEntropy
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! # Tests for conditional entropy of partitions and the partition by an event -/

open MeasureTheory
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy

-- The two atoms of the partition by an event.
example {α : Type*} (B : Set α) : partitionByEvent B true = B ∧ partitionByEvent B false = Bᶜ :=
  ⟨rfl, rfl⟩

-- For the empty event, one atom is empty and the other is the whole space.
example {α : Type*} :
    partitionByEvent (∅ : Set α) true = ∅ ∧ partitionByEvent (∅ : Set α) false = Set.univ := by
  simp [partitionByEvent]

-- A measurable event gives a measurable partition, here for a Dirac measure on `Bool`.
example : IsMeasurablePartition (Measure.dirac true) (partitionByEvent {true}) :=
  isMeasurablePartition_partitionByEvent _ (measurableSet_singleton true)

-- Conditioning on a partition with an empty atom: the term of the empty atom vanishes, so the
-- result is the entropy, as for the trivial partition.
example {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {ι : Type*}
    [Fintype ι] (ξ : ι → Set α) :
    condPartitionEntropy μ ξ (partitionByEvent ∅) = partitionEntropy μ ξ := by
  simp [condPartitionEntropy, partitionEntropy, partitionByEvent]

-- Under a Dirac measure every event has measure `0` or `1`, so the partition by an event has
-- entropy `0`, and so does its conditional entropy given the trivial partition.
example : condPartitionEntropy (Measure.dirac true) (partitionByEvent {true})
    (fun _ : Unit => Set.univ) = 0 := by
  rw [condPartitionEntropy_univ]
  simp [partitionEntropy, partitionByEvent]
