/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Species faces and invasion-rate criteria -/

open MeasureTheory Set

@[expose] public section

namespace Domains.Biology.Ecology.CommunityInvasion

open scoped NNReal

/-- Nonnegative species densities and real auxiliary variables.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, (2.1) and (3.1)](https://arxiv.org/abs/2007.09025v2). -/
abbrev State (n k : ℕ) := (Fin n → ℝ≥0) × (Fin k → ℝ)

variable {n k : ℕ}

/-- The closed face of a subcommunity allows loss of some or all of its species.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, §2.2, definition of S^I](https://arxiv.org/abs/2007.09025v2). -/
def closedFace (I : Finset (Fin n)) : Set (State n k) := {z | ∀ i ∉ I, z.1 i = 0}

/-- The relative interior of the subcommunity face: exactly the species in `I` are present.
The empty face has all densities zero and permits arbitrary auxiliary coordinates.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, §2.2, definition of S^I_+](https://arxiv.org/abs/2007.09025v2). -/
def face (I : Finset (Fin n)) : Set (State n k) :=
  {z | z ∈ closedFace I ∧ ∀ i ∈ I, 0 < z.1 i}

/-- The extinction boundary *within* a subcommunity face, not the full community boundary.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, §2.2, definition of S^I_0](https://arxiv.org/abs/2007.09025v2). -/
def boundaryFace (I : Finset (Fin n)) : Set (State n k) := closedFace I \ face I

/-- The relative face records the support of a single state by its positive coordinates.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, §2.2, definition of S^I_+](https://arxiv.org/abs/2007.09025v2).

The pointwise equivalence is derived here. -/
theorem mem_face_iff {I : Finset (Fin n)} {z : State n k} :
    z ∈ face I ↔ ∀ i, 0 < z.1 i ↔ i ∈ I := by
  constructor
  · rintro ⟨habs, hpres⟩ i
    refine ⟨fun h => ?_, hpres i⟩
    by_contra hi
    exact h.ne' (habs i hi)
  · intro h
    exact ⟨fun i hi => le_antisymm (not_lt.mp (fun hp => hi ((h i).mp hp))) bot_le,
      fun i hi => (h i).mpr hi⟩

/-- Distinct relative interiors of subcommunity faces are disjoint.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, §2.2](https://arxiv.org/abs/2007.09025v2).

This follows from the uniqueness of the positive-coordinate set. -/
theorem face_disjoint {I J : Finset (Fin n)} (h : I ≠ J) :
    Disjoint (face I : Set (State n k)) (face J) := by
  refine Set.disjoint_left.mpr fun z hi hj => h ?_
  exact Finset.ext fun i => ((mem_face_iff.mp hi) i).symm.trans ((mem_face_iff.mp hj) i)

/-- An ergodic invariant probability law with exactly the residents of `I`. The ergodicity
predicate is supplied by the corresponding chain or diffusion.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, §2.2, definition of M^{I,+}](https://arxiv.org/abs/2007.09025v2). -/
def ErgodicOn (ergodic : ProbabilityMeasure (State n k) → Prop) (I : Finset (Fin n))
    (μ : ProbabilityMeasure (State n k)) : Prop :=
  ergodic μ ∧ (μ : Measure (State n k)) (face I) = 1

/-- The invariant probabilities on a face, i.e. mixtures of its ergodic laws in the
ergodic-decomposition sense, allowing a general mixing measure. The region need not be a
closed set; this definition demands full measure of the region, not of its closure.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, Remark 2.5 and §2.2](https://arxiv.org/abs/2007.09025v2). -/
def InvariantOn (invariant : ProbabilityMeasure (State n k) → Prop) (region : Set (State n k))
    (μ : ProbabilityMeasure (State n k)) : Prop :=
  invariant μ ∧ (μ : Measure (State n k)) region = 1

/-- The family `E₁`: an ergodic law supports exactly `I`, all outsiders have negative rates on
all invariant mixtures on that face, and every mixture on its relative boundary has a positive
resident rate if `I` is nonempty. The inequalities encode the two finite maximum tests without
requiring a maximum over an empty index set.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, Definition 2.1, (2.8) and (2.9)](https://arxiv.org/abs/2007.09025v2). -/
def Attracting (invariant ergodic : ProbabilityMeasure (State n k) → Prop)
    (r : ProbabilityMeasure (State n k) → Fin n → ℝ) (I : Finset (Fin n)) : Prop :=
  (∃ μ, ErgodicOn ergodic I μ) ∧
  (∀ μ, InvariantOn invariant (face I) μ → ∀ i ∉ I, r μ i < 0) ∧
  (I.Nonempty → ∀ μ, InvariantOn invariant (boundaryFace I) μ → ∃ i ∈ I, 0 < r μ i)

/-- Each ergodic law on a non-attracting face has a positive rate for some species.
When there are no non-attracting faces the condition is vacuous.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, Theorem 2.6 and Theorem 3.5](https://arxiv.org/abs/2007.09025v2). -/
def Reinvadable (invariant ergodic : ProbabilityMeasure (State n k) → Prop)
    (r : ProbabilityMeasure (State n k) → Fin n → ℝ) : Prop :=
  ∀ J, ¬ Attracting invariant ergodic r J → ∀ μ, ErgodicOn ergodic J μ → ∃ i, 0 < r μ i

/-- A relative face is Borel, even though it is generally not closed.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, §2.2, definition of S^I_+](https://arxiv.org/abs/2007.09025v2).

Measurability follows from finitely many coordinate conditions. -/
theorem measurableSet_face (I : Finset (Fin n)) : MeasurableSet (face I : Set (State n k)) := by
  classical
  have he : (face I : Set (State n k)) = ⋂ i : Fin n,
      if i ∈ I then {z | 0 < z.1 i} else {z | z.1 i = 0} := by
    ext z
    rw [mem_face_iff, mem_iInter]
    constructor
    · intro h i
      by_cases hi : i ∈ I
      · simpa [hi] using (h i).mpr hi
      · have hn : z.1 i = 0 := le_antisymm (not_lt.mp (mt (h i).mp hi)) bot_le
        simpa [hi] using hn
    · intro h i
      by_cases hi : i ∈ I
      · have hp : 0 < z.1 i := by simpa [hi] using h i
        simp [hi, hp]
      · have hz : z.1 i = 0 := by simpa [hi] using h i
        simp [hi, hz]
  rw [he]
  refine MeasurableSet.iInter fun i => ?_
  have hm : Measurable (fun z : State n k => z.1 i) := (measurable_pi_apply i).comp measurable_fst
  by_cases hi : i ∈ I
  · simp only [hi, ite_true]
    exact (measurableSet_Ioi (a := (0 : ℝ≥0))).preimage hm
  · simp only [hi, ite_false]
    exact (measurableSet_singleton 0).preimage hm

/-- The full community's relative interior consists of states with all densities positive.

Source: Hening, Nguyen and Chesson, [arXiv:2007.09025v2, §2.2, definitions of S_+ and S^I_+](https://arxiv.org/abs/2007.09025v2).

This specialization of the support characterization is derived here. -/
theorem mem_full_face {z : State n k} :
    z ∈ face Finset.univ ↔ ∀ i, 0 < z.1 i := by
  rw [mem_face_iff]
  simp

end Domains.Biology.Ecology.CommunityInvasion
