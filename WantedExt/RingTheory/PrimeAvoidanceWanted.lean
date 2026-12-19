/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.RingTheory.Ideal.Prime

/-!
# Prime avoidance for subsets closed under addition and multiplication
-/

@[expose] public noncomputable section

namespace WantedExt.RingTheory.PrimeAvoidanceWanted

universe u

/--
**Prime avoidance.** Let `R` be a commutative ring, `n ≥ 1`, `a ⊆ R` a subset
with `x + y ∈ a` and `x * y ∈ a` whenever `x, y ∈ a`, and `p₁, …, pₙ` ideals
of `R` with `p₃, …, pₙ` prime (no ideal assumed prime when `n ≤ 2`). If
`a ⊈ pⱼ` for every `j`, then some `x ∈ a` lies in none of the `pⱼ`;
equivalently, if `a ⊆ p₁ ∪ … ∪ pₙ` then `a ⊆ pᵢ` for some `i`. In Lean,
`p : Fin n → Ideal R` with `(p i).IsPrime` for `2 ≤ i.val`, so `p 0` and
`p 1` are the two possibly nonprime ideals.

Source: Allen Altman and Steven Kleiman, _A Term of Commutative Algebra_,
version of September 1, 2013, Lemma (3.19) (Prime Avoidance), p. 13,
`https://web.mit.edu/18.705/www/13Ed.pdf`.
-/
public theorem_wanted primeAvoidance
    {R : Type u} [CommRing R]
    (n : ℕ) (hn : 1 ≤ n)
    (a : Set R)
    (hadd : ∀ x y : R, x ∈ a → y ∈ a → x + y ∈ a)
    (hmul : ∀ x y : R, x ∈ a → y ∈ a → x * y ∈ a)
    (p : Fin n → Ideal R)
    (hprime : ∀ i : Fin n, 2 ≤ i.val → (p i).IsPrime) :
    ((∀ j : Fin n, ¬ (a ⊆ ↑(p j))) → ∃ x ∈ a, ∀ j : Fin n, x ∉ p j) ∧
    ((a ⊆ ⋃ j, ↑(p j)) → ∃ i : Fin n, a ⊆ ↑(p i))

end WantedExt.RingTheory.PrimeAvoidanceWanted
