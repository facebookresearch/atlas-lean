/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod

/-!
# Finite probability vectors

The lightweight predicate for a probability vector on a finite type,
shared by modules that need only the predicate (such as
expectation-maximization) without the coupling and transport API of
`MathlibExt.Probability.FiniteTransport`, which re-exports it.
-/

set_option autoImplicit false

open scoped BigOperators

@[expose] public section

namespace MathlibExt.Probability.FiniteDist

/-- **Probability distributions on a finite latent space.** A function $q : Z \to \mathbb{R}$ on a
finite set $Z$ is a probability distribution when $q(z) \ge 0$ for every $z \in Z$ and
$\sum_{z \in Z} q(z) = 1$. -/
def IsDist {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- **Product of finite probability distributions.** If `p` and `q` are probability
distributions on finite types, their independent product `p x * q y` is a probability
distribution on the product type. -/
theorem isDist_product {α β : Type*} [Fintype α] [Fintype β]
    {p : α → ℝ} {q : β → ℝ} (hp : IsDist p) (hq : IsDist q) :
    IsDist (fun x : α × β => p x.1 * q x.2) := by
  constructor
  · intro x
    exact mul_nonneg (hp.1 x.1) (hq.1 x.2)
  · rw [Fintype.sum_prod_type, ← Fintype.sum_mul_sum, hp.2, hq.2, one_mul]

end MathlibExt.Probability.FiniteDist
