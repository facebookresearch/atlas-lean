/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.RingTheory.Ideal.Prime

set_option autoImplicit false

@[expose] public noncomputable section

namespace WantedExt.RingTheory.MaximalDisjointIdealIsPrimeWanted

/-- **Ideals maximal among those disjoint from a multiplicative subset are prime.**
Let `R` be a commutative ring, `S ⊆ R` with `1 ∈ S` and closed under multiplication,
and `a` an ideal of `R` with `Disjoint a S`.
Let `Σ` be the ideals `b ⊇ a` with `Disjoint b S`, ordered by inclusion.
Then `Σ` has a maximal element, and every maximal element of `Σ` is a prime ideal.
Altman and Kleiman, _A Term of Commutative Algebra_ (Sept. 1, 2013),
Prop. (3.12), pp. 12-13 (multiplicative subsets as in Def. (2.1), p. 7);
J. S. Milne, _A Primer of Commutative Algebra_ (v4.03, 2020), §2, Prop. 2.2, p. 5. -/
public theorem_wanted maximalDisjointIdealsExistAndArePrime
  {R : Type*} [CommRing R]
  (S : Set R) (hS1 : 1 ∈ S) (hSmul : ∀ x y : R, x ∈ S → y ∈ S → x * y ∈ S)
  (a : Ideal R) (haS : Disjoint (a : Set R) S) :
  (∃ p : Ideal R, a ≤ p ∧ Disjoint (p : Set R) S ∧
    ∀ b : Ideal R, a ≤ b → Disjoint (b : Set R) S → p ≤ b → b ≤ p) ∧
  (∀ p : Ideal R, a ≤ p → Disjoint (p : Set R) S →
    (∀ b : Ideal R, a ≤ b → Disjoint (b : Set R) S → p ≤ b → b ≤ p) →
    p.IsPrime)

end WantedExt.RingTheory.MaximalDisjointIdealIsPrimeWanted
