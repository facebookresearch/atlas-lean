/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-!
# Word-hyperbolicity via the four-point condition

`Group.IsWordHyperbolic G` says that `G` has a finite generating set whose word metric (the
infimum of word lengths over `S ∪ S⁻¹`) satisfies Gromov's four-point hyperbolicity condition.
`Group.IsHyperbolic` (`MathlibExt.GroupTheory.HyperbolicGroup`) is the Gromov-product formulation
through `Group.Generators`; the two are classically equivalent, but no equivalence is proved
here, so statements that use this encoding keep it.

This predicate was relocated unchanged, apart from the namespace, from the statement of the
word-hyperbolic residual finiteness conjecture entry (M. Bestvina, *Questions in Geometric Group
Theory*, Question 1.15), so that the statements that use it share one definition.
-/

namespace Group

/-- Word-hyperbolicity: the group admits a finite generating set whose word
metric (infimum of word lengths in `S ∪ S⁻¹`) satisfies Gromov's four-point
hyperbolicity condition. -/
def IsWordHyperbolic (G : Type*) [Group G] : Prop :=
  ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧ ∃ δ : ℝ, 0 ≤ δ ∧
    ∀ x y z t : G,
      let d : G → G → ℝ :=
        fun a b =>
          ((sInf { n : ℕ | ∃ w : List G, w.prod = a⁻¹ * b ∧ w.length = n ∧ ∀ c ∈ w, c ∈ S ∨ c⁻¹ ∈ S } : ℕ) : ℝ);
      d x z + d y t ≤ max (d x y + d z t) (d x t + d y z) + 2 * δ

end Group
