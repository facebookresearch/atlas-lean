/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.ExpectedUtility.PartitionDependent

/-!
# Tests for partition-dependent expected utility on a filtration

The algebra of a description contains `∅` and `S`, constant acts are expressible under every
description, and the act that agrees with `f` on `S`, or with `h` off `∅`, is `f`, or `h`. On a
one-point state space, the one-description filtration with expected utility of a two-prize lottery
and constant support admits a PDEU representation, so the definition can be met.
-/

open Set Convexity
open MathlibExt.Economics.ExpectedUtility

namespace Domains.Economics.ExpectedUtility.PartitionDependent

example {S : Type*} (π : Finpartition (univ : Set S)) : (∅ : Set S) ∈ cellAlgebra π :=
  ⟨∅, Finset.empty_subset _, by simp⟩

example {S : Type*} (π : Finpartition (univ : Set S)) : (univ : Set S) ∈ cellAlgebra π :=
  ⟨π.parts, subset_rfl, by rw [Set.sUnion_eq_biUnion]; simpa using π.sup_parts.symm⟩

/-- A constant act is expressible under every description. -/
example {S X : Type*} (π : Finpartition (univ : Set S)) (p : StdSimplex ℝ X) :
    IsDescribable π (fun _ ↦ p) := by
  intro q
  by_cases h : p = q
  · subst h
    exact ⟨π.parts, subset_rfl, by rw [Set.sUnion_eq_biUnion]; simpa using π.sup_parts.symm⟩
  · refine ⟨∅, Finset.empty_subset _, ?_⟩
    ext s
    simp [h]

example {S X : Type*} (f h : S → StdSimplex ℝ X) : actOnEvent univ f h = f := by
  funext s
  simp [actOnEvent]

example {S X : Type*} (f h : S → StdSimplex ℝ X) : actOnEvent ∅ f h = h := by
  funext s
  simp [actOnEvent]

/-- The description of the one-point state space by its single cell. -/
private def unitDescription : Finpartition (univ : Set Unit) :=
  Finpartition.indiscrete (by simp)

/-- Expected utility of a lottery over two prizes, `1` for `true` and `0` for `false`. -/
private noncomputable def boolUtility : StdSimplex ℝ Bool → ℝ :=
  expectedUtility fun b ↦ if b then 1 else 0

/-- On a one-point state space, the filtration with the single description `{S}` and horizon `0`,
with preferences ranked by expected utility of a two-prize lottery, admits a PDEU
representation. -/
example : AdmitsPDEU
    (fun _ f g ↦ describedExpectedUtility boolUtility (fun _ ↦ 1) unitDescription g ≤
      describedExpectedUtility boolUtility (fun _ ↦ 1) unitDescription f)
    (fun _ ↦ unitDescription) 0 := by
  refine ⟨boolUtility, fun _ ↦ 1, fun α h0 h1 p q ↦ expectedUtility_mix _ α h0 h1 p q,
    ⟨StdSimplex.single true, StdSimplex.single false, ?_⟩, fun t _ ↦ ⟨fun _ _ ↦ zero_le_one, ?_⟩,
    fun t _ f g _ _ ↦ Iff.rfl⟩
  · simp [boolUtility, expectedUtility_single]
  · simp [unitDescription, Finpartition.indiscrete]

/-- The one-description sequence is a filtration with horizon `0`. -/
example : IsDescriptionFiltration (fun _ ↦ unitDescription) 0 := by
  refine ⟨rfl, fun t ht ↦ ?_⟩
  exact absurd ht (by norm_cast)

end Domains.Economics.ExpectedUtility.PartitionDependent
