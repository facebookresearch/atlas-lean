/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

/-!
# Occupied quotient classes and a sumset bound

## References

* B. Green, *Additive Combinatorics*, Oxford C3.10 (2025), §5.3.
-/

namespace Finset
open scoped Pointwise

/-- **Sumset bound from an occupied quotient and a single fiber.**
Let $\pi:G\to K$ be a homomorphism of additive commutative groups, $A,B\subseteq G$ finite,
and $t\in K$. The sumset $A+B$ has at least $|\pi(A)|\,|B\cap\pi^{-1}(t)|$ elements. Thus
one may use the largest fiber of $B$: choosing one representative in $A$ of each occupied
coset of $\ker\pi$ gives pairwise disjoint translates of that fiber. No covering or doubling
hypothesis is required.

Source: B. Green, [*Additive Combinatorics*](https://people.maths.ox.ac.uk/greenbj/papers/C3.10-Oxford-2025.pdf), Oxford C3.10 (2025), §5.3, proof of Theorem 5.2 after (5.19), p. 29. This exact bound for two arbitrary sets is derived here from the coset-covering step. -/
public theorem occupied_cosets_mul_fiber_le_sumset {G K : Type*} [AddCommGroup G] [AddCommGroup K]
    [DecidableEq G] [DecidableEq K] (π : G →+ K) (A B : Finset G) (t : K) :
    (A.image π).card * (B.filter fun b => π b = t).card ≤ (A+B).card := by
  classical
  let C := A.image π
  let F := B.filter fun b => π b = t
  have repr (u : C) : ∃ a ∈ A, π a = u := mem_image.mp u.2
  choose r hr he using repr
  let f (z : C × F) : ↥(A+B) := ⟨r z.1 + z.2.1, add_mem_add (hr _) (mem_filter.mp z.2.2).1⟩
  have hf : Function.Injective f := by
    rintro ⟨u,b⟩ ⟨v,c⟩ h
    have hh : r u + (b : G) = r v + (c : G) := congrArg Subtype.val h
    have hπ := congrArg π hh
    simp only [map_add,he,(mem_filter.mp b.2).2,(mem_filter.mp c.2).2,add_left_inj] at hπ
    obtain rfl : u = v := Subtype.ext hπ
    exact Prod.ext rfl (Subtype.ext (add_left_cancel hh))
  simpa [C,F] using Fintype.card_le_of_injective f hf

end Finset
