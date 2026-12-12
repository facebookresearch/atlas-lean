/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Integral dependence over an ideal

An element of a ring extension satisfying a monic equation whose coefficients
lie in powers of an ideal, after applying the structure map.
-/

@[expose] public noncomputable section

namespace WantedExt.RingTheory.IntegralOverIdeal

/-- **Integral dependence over an ideal.** Let `φ : R →+* S` be a unital homomorphism of
commutative rings and `I : Ideal R`. An element `x : S` is *integral over `I`* (along `φ`) if
for some `n ≥ 1` there are coefficients `a : Fin n → R` with `a j ∈ I ^ (j.val + 1)` for all
`j` such that `x ^ n + ∑ j, φ (a j) * x ^ (n - 1 - j.val) = 0`.
For `S = R` with `φ = RingHom.id R`, the set of such elements is the *integral closure* of
`I`, and `I` is *integrally closed* when it equals its closure.

Source: The Stacks Project, Tag 00H2, <https://stacks.math.columbia.edu/tag/00H2>;
I. Swanson and C. Huneke, *Integral Closure of Ideals, Rings, and Modules*,
Definition 1.1.1, p. 2, <https://www.math.purdue.edu/~iswanso/book/SwansonHuneke.pdf>. -/
public def_wanted IsIntegralOverIdeal {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (I : Ideal R) (x : S) :
    { p : Prop // p ↔ ∃ (n : ℕ), 1 ≤ n ∧ ∃ (a : Fin n → R),
      (∀ j, a j ∈ I ^ (j.val + 1)) ∧
      x ^ n + ∑ j, φ (a j) * x ^ (n - 1 - j.val) = 0 }

/-- **Integral closure of an ideal.** Let `I : Ideal R` with `R` commutative. The *integral
closure* of `I` is the set of elements of `R` integral over `I` along `RingHom.id R`, i.e. the
`S = R`, `φ = RingHom.id R` instance of integral dependence over an ideal:
`integralClosureOfIdeal I = {x | ∃ (n : ℕ), 1 ≤ n ∧ ∃ (a : Fin n → R),
(∀ j, a j ∈ I ^ (j.val + 1)) ∧ x ^ n + ∑ j, (RingHom.id R) (a j) * x ^ (n - 1 - j.val) = 0}`.

Source: The Stacks Project, Tag 00H2, paragraph following Definition 10.38.1,
<https://stacks.math.columbia.edu/tag/00H2>. -/
public def integralClosureOfIdeal {R : Type*} [CommRing R] (I : Ideal R) : Set R :=
  { x | ∃ (n : ℕ), 1 ≤ n ∧ ∃ (a : Fin n → R),
    (∀ j, a j ∈ I ^ (j.val + 1)) ∧
    x ^ n + ∑ j, (RingHom.id R) (a j) * x ^ (n - 1 - j.val) = 0 }

/-- **Integrally closed ideal.** An ideal `I : Ideal R` is *integrally closed* if it equals
its integral closure: `IsIntegrallyClosed I ↔ (I : Set R) = integralClosureOfIdeal I`.

Source: I. Swanson and C. Huneke, *Integral Closure of Ideals, Rings, and Modules*,
Definition 1.1.1, p. 2, <https://www.math.purdue.edu/~iswanso/book/SwansonHuneke.pdf>. -/
public def IsIntegrallyClosed {R : Type*} [CommRing R] (I : Ideal R) : Prop :=
  (I : Set R) = integralClosureOfIdeal I

end WantedExt.RingTheory.IntegralOverIdeal
