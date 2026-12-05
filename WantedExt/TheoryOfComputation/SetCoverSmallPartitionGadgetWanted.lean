/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Approximation.SetCoverPartitionGadget
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Log

@[expose] public section

set_option autoImplicit false

namespace Cslib.SetCoverSmallPartitionGadgetWanted

/-- **Small Set Cover partition gadgets exist.** For every finite label type `Γ` and every
`t ≥ 1`, there is a finite universe `U` and a family of sides `side : Γ → Set U` separating
up to `t` labels, with `U` of size at most `2 ^ t * (t * ⌈log₂ (2 * |Γ| + 1)⌉ + 1)`.

Finiteness is rendered as `Fintype`, which also supplies the cardinalities in the bound;
`Nat.clog 2` renders the ceiling of the base-`2` logarithm. The bound is proved by choosing
the points of `U` independently and uniformly from the Boolean cube: each of the at most
`(2 * |Γ| + 1) ^ t` signed requests on at most `t` labels is then witnessed with probability
at least `2 ^ (-t)`, so a union bound leaves positive probability that all are witnessed at
once.

Sources: C. Lund and M. Yannakakis, *On the Hardness of Approximating Minimization
Problems*, J. ACM 41(5) (1994), 960–981,
[§3.1 and §3.2, Lemma 3.2](https://doi.org/10.1145/185675.306789); U. Feige,
*A Threshold of ln n for Approximating Set Cover*, J. ACM 45(4) (1998), 634–652,
[Definition 3.1(4)](https://doi.org/10.1145/285055.285059); N. Alon and J. H. Spencer,
*The Probabilistic Method*, 4th ed., Wiley, 2016, for the probabilistic method. -/
theorem_wanted small_partition_gadget_exists (Γ : Type*) [Fintype Γ] (t : ℕ) (ht : 1 ≤ t) :
    ∃ (U : Type*) (_ : Fintype U) (side : Γ → Set U),
      Cslib.Algorithms.Approximation.SeparatesUpTo side t ∧
        Fintype.card U ≤ 2 ^ t * (t * Nat.clog 2 (2 * Fintype.card Γ + 1) + 1)

end Cslib.SetCoverSmallPartitionGadgetWanted
