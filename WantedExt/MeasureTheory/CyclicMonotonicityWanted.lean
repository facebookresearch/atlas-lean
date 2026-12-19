/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic

/-! # Cyclical monotonicity of transport subsets -/

@[expose] public section

open scoped BigOperators

namespace MathlibExt.MeasureTheory.CyclicMonotonicityWanted

/-- **$c$-cyclical monotonicity.** For nonempty types `X` and `Y` and a cost
`c : X × Y → ℝ`, the predicate on subsets `Γ` holds exactly when, for every `N ≥ 1`,
every tuple `p : Fin N → X × Y` with all `p i ∈ Γ`, and every permutation `σ` of `Fin N`,
`∑ i, c (p i) ≤ ∑ i, c ((p i).1, (p (σ i)).2)`. Only targets are permuted; pairs may repeat.

Sources: C. Villani, *Optimal Transport: Old and New*, Springer, 2009, Chapter 5,
Definition 5.1; F. Santambrogio, *Optimal Transport for Applied Mathematicians*,
Birkhäuser, 2015, Section 1.6.2. -/
def_wanted IsCCyclicallyMonotone {X Y : Type*} [Nonempty X] [Nonempty Y]
    (c : X × Y → ℝ) :
    {P : Set (X × Y) → Prop // ∀ Γ : Set (X × Y), P Γ ↔
      ∀ (N : ℕ), 1 ≤ N → ∀ (p : Fin N → X × Y), (∀ i, p i ∈ Γ) →
        ∀ σ : Equiv.Perm (Fin N),
          ∑ i, c (p i) ≤ ∑ i, c ((p i).1, (p (σ i)).2)}

end MathlibExt.MeasureTheory.CyclicMonotonicityWanted
