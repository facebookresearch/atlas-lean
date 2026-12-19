/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.RadicalIdealsAlgebraicSubsets

/-!
# Tests for the correspondence between radical ideals and algebraic subsets

A maximal ideal is radical, so it is the vanishing ideal of its zero set; the whole space is the
zero set of the empty set of polynomials, so it is the zero set of its vanishing ideal.
-/

namespace MathlibExtTest.RingTheory.RadicalIdealsAlgebraicSubsets

open MetaMathlibExt MvPolynomial

example (k : Type*) [Field k] [IsAlgClosed k] (𝔪 : Ideal (MvPolynomial (Fin 2) k))
    [𝔪.IsMaximal] : vanishingIdeal k (zeroLocus k 𝔪) = 𝔪 :=
  ((zeroLocus_vanishingIdeal_bijection 2).1 𝔪 (Ideal.IsMaximal.isPrime inferInstance).isRadical).2

example (k : Type*) [Field k] [IsAlgClosed k] :
    zeroLocus k (vanishingIdeal k (Set.univ : Set (Fin 3 → k))) = Set.univ :=
  ((zeroLocus_vanishingIdeal_bijection 3).2 Set.univ ⟨∅, by simp⟩).2

end MathlibExtTest.RingTheory.RadicalIdealsAlgebraicSubsets
