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

/-- **Integral dependence over an ideal.** Let $\varphi : R \to S$ be a unital homomorphism of
commutative rings and $I$ an ideal of $R$. An element $x \in S$ is *integral over $I$* (along
$\varphi$) if for some $n \ge 1$ there are coefficients $a_0, \dots, a_{n-1} \in R$ with
$a_j \in I^{j+1}$ for every $j$ such that $x^n + \sum_{j=0}^{n-1} \varphi(a_j)\,x^{n-1-j} = 0$.
For $S = R$ with $\varphi$ the identity, the set of such elements is the *integral closure* of
$I$, and $I$ is *integrally closed* when it equals its closure.

Source: The Stacks Project, Tag 00H2, <https://stacks.math.columbia.edu/tag/00H2>;
I. Swanson and C. Huneke, *Integral Closure of Ideals, Rings, and Modules*,
Definition 1.1.1, p. 2, <https://www.math.purdue.edu/~iswanso/book/SwansonHuneke.pdf>. -/
public def_wanted IsIntegralOverIdeal {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (I : Ideal R) (x : S) :
    { p : Prop // p ↔ ∃ (n : ℕ), 1 ≤ n ∧ ∃ (a : Fin n → R),
      (∀ j, a j ∈ I ^ (j.val + 1)) ∧
      x ^ n + ∑ j, φ (a j) * x ^ (n - 1 - j.val) = 0 }

/-- **Integral closure of an ideal.** Let $I$ be an ideal of a commutative ring $R$. The *integral
closure* of $I$ is the set of elements of $R$ integral over $I$ along the identity homomorphism:
the set of $x \in R$ such that for some $n \ge 1$ there are $a_0, \dots, a_{n-1} \in R$ with
$a_j \in I^{j+1}$ for every $j$ and $x^n + \sum_{j=0}^{n-1} a_j\,x^{n-1-j} = 0$.

Source: The Stacks Project, Tag 00H2, paragraph following Definition 10.38.1,
<https://stacks.math.columbia.edu/tag/00H2>. -/
public def integralClosureOfIdeal {R : Type*} [CommRing R] (I : Ideal R) : Set R :=
  { x | ∃ (n : ℕ), 1 ≤ n ∧ ∃ (a : Fin n → R),
    (∀ j, a j ∈ I ^ (j.val + 1)) ∧
    x ^ n + ∑ j, (RingHom.id R) (a j) * x ^ (n - 1 - j.val) = 0 }

/-- **Integrally closed ideal.** An ideal $I$ of a commutative ring $R$ is *integrally closed* if
it equals its integral closure, as subsets of $R$.

Source: I. Swanson and C. Huneke, *Integral Closure of Ideals, Rings, and Modules*,
Definition 1.1.1, p. 2, <https://www.math.purdue.edu/~iswanso/book/SwansonHuneke.pdf>. -/
public def IsIntegrallyClosed {R : Type*} [CommRing R] (I : Ideal R) : Prop :=
  (I : Set R) = integralClosureOfIdeal I

end WantedExt.RingTheory.IntegralOverIdeal
