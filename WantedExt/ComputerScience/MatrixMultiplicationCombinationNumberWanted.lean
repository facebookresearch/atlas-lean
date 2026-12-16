/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Multiset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

/-!
# The `S`-combination number of matrix multiplication

Hong and Kung bound the input–output cost of evaluating multivariate polynomial expressions
through the `S`-combination number `H(S)`: the largest number of terms of at most `S` of the
expressions that can be obtained, directly or by multiplication, from a set of at most `S`
indeterminates or products of indeterminates. This module defines `H(S)` for a problem of
evaluating polynomial expressions, with each term given as the multiset of its indeterminates,
and states their Lemma 6.1: for classical matrix multiplication `H(S) = O(S^{3/2})`, with a
constant independent of the sizes of the matrices.

## References

* [J.-W. Hong and H. T. Kung, *I/O Complexity: The Red-Blue Pebble Game*
  (§6, Lemma 6.1)][hong1981io]
-/

@[expose] public section

namespace Cslib.Algorithms.IOComplexity

/-- A problem of evaluating multivariate polynomial expressions, indexed by `ι`, in indeterminates
of type `V`: the expression `y` is the sum of the distinct terms `terms y`, each term (a product of
indeterminates) being given as the finite multiset of its indeterminates.

Source: [J.-W. Hong and H. T. Kung, *I/O Complexity: The Red-Blue Pebble Game* (§6)][hong1981io]. -/
structure PolynomialEvaluation (V ι : Type*) where
  terms : ι → Finset (Multiset V)

variable {V ι : Type*}

/-- A term `t`, a product of indeterminates given as the multiset of its indeterminates, can be
obtained from a set `X` of indeterminates or products of indeterminates, given in the same way,
directly or by multiplying elements of `X`: `t` is the product of a nonempty finite collection of
elements of `X`, in which an element may occur several times.

Source: [J.-W. Hong and H. T. Kung, *I/O Complexity: The Red-Blue Pebble Game* (§6)][hong1981io]. -/
def ObtainableFrom (X : Finset (Multiset V)) (t : Multiset V) : Prop :=
  ∃ s : Multiset (Multiset V), s ≠ 0 ∧ (∀ u ∈ s, u ∈ X) ∧ s.sum = t

open Classical in
/-- `h(y, X)`: the number of terms of the expression `y` of a polynomial evaluation problem `P`
that can be obtained from the set `X` of indeterminates or products of indeterminates, directly
or by multiplying elements of `X`.

Source: [J.-W. Hong and H. T. Kung, *I/O Complexity: The Red-Blue Pebble Game* (§6)][hong1981io]. -/
noncomputable def termCount (P : PolynomialEvaluation V ι) (y : ι) (X : Finset (Multiset V)) :
    ℕ :=
  ((P.terms y).filter (ObtainableFrom X)).card

/-- `h(Y, X)`: the sum, over the expressions `y` of the set `Y`, of the number of terms of `y` that
can be obtained from the set `X` of indeterminates or products of indeterminates, directly or by
multiplying elements of `X`.

Source: [J.-W. Hong and H. T. Kung, *I/O Complexity: The Red-Blue Pebble Game* (§6)][hong1981io]. -/
noncomputable def termCountSet (P : PolynomialEvaluation V ι) (Y : Finset ι)
    (X : Finset (Multiset V)) : ℕ :=
  ∑ y ∈ Y, termCount P y X

/-- The `S`-combination number `H(S)` of a problem `P` of evaluating finitely many polynomial
expressions: the largest number `h(Y, X)` of terms of the expressions of a set `Y` of at most `S`
of them that can be obtained, directly or by multiplication, from a set `X` of at most `S`
indeterminates or products of indeterminates. The values `h(Y, X)` are bounded by the total number
of terms, so the supremum is a maximum.

Source: [J.-W. Hong and H. T. Kung, *I/O Complexity: The Red-Blue Pebble Game* (§6)][hong1981io]. -/
noncomputable def combinationNumber [Fintype ι] (P : PolynomialEvaluation V ι) (S : ℕ) : ℕ :=
  sSup {N | ∃ (Y : Finset ι) (X : Finset (Multiset V)), Y.card ≤ S ∧ X.card ≤ S ∧
    termCountSet P Y X = N}

/-- Classical multiplication `C = A B` of an `n × r` matrix `A` by an `r × m` matrix `B` of
indeterminates as a polynomial evaluation problem: the indeterminates are the entries `A i k`
(`Sum.inl (i, k)`) and `B k j` (`Sum.inr (k, j)`), and the expression `C i j = ∑ k, A i k * B k j`
has the terms `A i k * B k j` for the `r` indices `k`.

Source: [J.-W. Hong and H. T. Kung, *I/O Complexity: The Red-Blue Pebble Game* (§6)][hong1981io]. -/
def matMul (n r m : ℕ) :
    PolynomialEvaluation ((Fin n × Fin r) ⊕ (Fin r × Fin m)) (Fin n × Fin m) where
  terms ij := Finset.univ.image fun k : Fin r =>
    ({Sum.inl (ij.1, k), Sum.inr (k, ij.2)} : Multiset ((Fin n × Fin r) ⊕ (Fin r × Fin m)))

/-- **The `S`-combination number of matrix multiplication** (Hong and Kung, Lemma 6.1). For
classical multiplication of matrices of indeterminates, the `S`-combination number `H(S)` is
`O(S^{3/2})`: there is a constant `C` such that `H(S) ≤ C S^{3/2}` for every `S` and every size
`n × r` by `r × m` of the factors.

Source: [J.-W. Hong and H. T. Kung, *I/O Complexity: The Red-Blue Pebble Game*
(§6, Lemma 6.1)][hong1981io]. -/
public theorem_wanted combinationNumber_matMul_le :
    ∃ C : ℝ, ∀ n r m S : ℕ, (combinationNumber (matMul n r m) S : ℝ) ≤ C * (S : ℝ) ^ (3 / 2 : ℝ)

end Cslib.Algorithms.IOComplexity
