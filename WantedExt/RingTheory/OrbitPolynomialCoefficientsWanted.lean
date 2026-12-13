/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.RingTheory.Invariant.Basic

@[expose] public section

namespace WantedExt.RingTheory.OrbitPolynomialCoefficientsWanted

open Polynomial

/-- **Orbit polynomial coefficients for an element of an extended ideal.**
Let a finite group `G` of order `n` act by ring automorphisms on a commutative ring `A`
with identity. For an ideal `J` of the fixed subring `Aᴳ`, let `JA` be its extension
along the inclusion `Aᴳ → A`. For every `a ∈ JA`, there are `c₁, …, cₙ ∈ J` such that
\[
\prod_{g \in G}(T-g(a)) = T^n + \sum_{i=0}^{n-1} c_{i+1}T^{n-1-i}
\]
in `A[T]`, with each coefficient viewed in `A` through the inclusion `Aᴳ → A`.

Source: The Stacks Project, revision 58aa526, More on Algebra, Lemma 15.112.3
and its proof, https://stacks.math.columbia.edu/tag/0H34. -/
public theorem_wanted orbitPolynomialCoefficients
    (G A : Type*) [Group G] [Fintype G] [CommRing A] [MulSemiringAction G A]
    (n : ℕ) (hcard : Fintype.card G = n)
    (J : Ideal (FixedPoints.subring A G)) (a : A)
    (ha : a ∈ J.map (FixedPoints.subring A G).subtype) :
    ∃ c : Fin n → FixedPoints.subring A G,
      (∀ i, c i ∈ J) ∧
      MulSemiringAction.charpoly G a =
        (X : A[X]) ^ n + ∑ i : Fin n, C (c i : A) * X ^ (n - 1 - i.val)

end WantedExt.RingTheory.OrbitPolynomialCoefficientsWanted
