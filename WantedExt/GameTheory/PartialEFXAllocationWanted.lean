/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.FairDivision.Indivisible
public import Mathlib.Basic.NNReal.Defs

/-!
# Partial EFX allocations with an unallocated pool

Goods are the elements of a finite type `γ`, so `Finset γ` represents their subsets.
Agents form a finite type `ι`. Valuations are general monotone bundle valuations;
additivity is not assumed. Partial bundles are pairwise disjoint and need not cover
all goods. EFX quantifies over every good in the other agent's bundle.

`additive_efx_iff` restates `MathlibExt.GameTheory.FairDivision.Indivisible.IsEFX` in the same
bundle-inequality form.
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.GameTheory.PartialEFXAllocationWanted

open scoped NNReal
open MathlibExt.GameTheory.FairDivision.Indivisible

/-- Nonnegative monotone bundle valuations, normalized at the empty bundle. -/
def ValuationProfile (ι γ : Type*) :=
  {v : ι → Finset γ → ℝ≥0 // (∀ i, Monotone (v i)) ∧ ∀ i, v i ∅ = 0}

/-- A tuple of pairwise disjoint bundles; some goods may be unallocated. -/
def PartialAllocation (ι γ : Type*) :=
  {X : ι → Finset γ // Pairwise fun i j => Disjoint (X i) (X j)}

/-- The goods outside the union of the allocated bundles. -/
def unallocatedPool {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq γ]
    (X : PartialAllocation ι γ) : Finset γ :=
  Finset.univ \ Finset.univ.biUnion X.val

/-- A partial allocation is complete when its pool is empty. -/
def IsComplete {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq γ]
    (X : PartialAllocation ι γ) : Prop :=
  unallocatedPool X = ∅

/-- For a factor `α` with `0 < α ≤ 1`, the partial allocation `X` is `α`-EFX for `v` when,
for all agents `i` and `j` and every good `g ∈ X j`, `α * v i ((X j).erase g) ≤ v i (X i)`. -/
def IsApproxEFX {ι γ : Type*} [DecidableEq γ]
    (v : ValuationProfile ι γ) (X : PartialAllocation ι γ) (α : ℝ≥0) : Prop :=
  0 < α ∧ α ≤ 1 ∧
    ∀ i j, ∀ g ∈ X.val j, α * v.val i ((X.val j).erase g) ≤ v.val i (X.val i)

/-- Agent `i` envies the pool when its value for the pool is strictly larger than its value for
its own bundle: `v i (X i) < v i (unallocatedPool X)`. -/
def EnviesPool {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq γ]
    (v : ValuationProfile ι γ) (X : PartialAllocation ι γ) (i : ι) : Prop :=
  v.val i (X.val i) < v.val i (unallocatedPool X)

/-- For additive real-valued valuations `v : ι → γ → ℝ` and a total allocation `A : γ → ι`,
`IsEFX v A` holds exactly when, for all agents `i` and `j` and every good `g ∈ bundle A j`,
`bundleValue v i ((bundle A j).erase g) ≤ bundleValue v i (bundle A i)`. -/
theorem additive_efx_iff {ι γ : Type*} [Fintype γ] [DecidableEq γ] [DecidableEq ι]
    (v : ι → γ → ℝ) (A : γ → ι) :
    (∀ i j, ∀ g ∈ bundle A j,
      bundleValue v i ((bundle A j).erase g) ≤ bundleValue v i (bundle A i)) ↔
      IsEFX v A :=
  Iff.rfl

/-- **EFX for a partial allocation with general monotone valuations.** For finite agents
and goods, define the predicate that holds exactly when every agent `i` values its own
bundle at least as much as every agent `j`'s bundle after removal of any one good `g ∈ X j`.
`ValuationProfile` enforces nonnegativity, monotonicity and normalization;
`PartialAllocation` enforces disjointness. The associated pool, completeness,
`α`-EFX for `0 < α ≤ 1`, and strict pool envy are `unallocatedPool`, `IsComplete`,
`IsApproxEFX`, and `EnviesPool`.

Sources: Chaudhury, Kavitha, Mehlhorn and Sgouritsa, "A Little Charity Guarantees
Almost Envy-Freeness", SODA 2020; SIAM Journal on Computing 50(4) (2021),
arXiv:1907.04596; Plaut and Roughgarden, "Almost Envy-Freeness with General
Valuations", SODA 2018; SIAM Journal on Discrete Mathematics 34(2) (2020). -/
def_wanted partialEFXPredicate {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq γ]
    (v : ValuationProfile ι γ) (X : PartialAllocation ι γ) :
    {efx : Prop // efx ↔
      ∀ i j, ∀ g ∈ X.val j, v.val i ((X.val j).erase g) ≤ v.val i (X.val i)}

end WantedExt.GameTheory.PartialEFXAllocationWanted
