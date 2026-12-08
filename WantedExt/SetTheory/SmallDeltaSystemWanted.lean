/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.SetTheory.Cardinal.Cofinality.StationaryFixedCofinality
public import MathlibExt.SetTheory.InfinitaryCombinatorics.DeltaSystem

/-! # The Δ-system lemma for families of small sets -/

@[expose] public section

open Cardinal

namespace MathlibExt.SetTheory.DeltaSystemWanted

universe u

/-- Let `ℵ₀ ≤ κ < μ`, with `μ` regular, and suppose that for every ordinal `β < μ.ord`
there are fewer than `μ` subsets of `β.ToType` of cardinality less than `κ`. Every family
of at least `μ` sets, each of cardinality less than `κ`, contains a Δ-system of size
exactly `μ` with some root.

Source: J. D. Monk, *Notes on Set Theory*, July 22, 2024, Chapter 24, Theorem 24.3
and its proof; Theorem 24.4 gives the indexed form,
<https://euclid.colorado.edu/~monkd/full.pdf>. -/
theorem_wanted exists_deltaSystem_of_isRegular_of_small_subsets
    {α : Type u} {κ μ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hκμ : κ < μ)
    (hreg : μ.IsRegular)
    (hsubsets : ∀ β : Ordinal.{u}, β < μ.ord →
      #{s : Set β.ToType | #s < κ} < μ)
    (A : Set (Set α)) (hsmall : ∀ s ∈ A, #s < κ) (hsize : μ ≤ #A) :
    ∃ B ⊆ A, #B = μ ∧ ∃ r : Set α, MetaMathlibExt.IsDeltaSystem B r

end MathlibExt.SetTheory.DeltaSystemWanted

end
