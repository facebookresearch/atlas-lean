/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralizedMarkovCharacteristic

/-!
# Computation in the generalized Markov tree

For a natural number $k$, the equation and positivity of all three entries characterize
$k$-generalized Markov triples. Appending a direction to a path in $MT(k)$ evaluates the
corresponding Vieta jump on the preceding vertex.

## References

* Yasuaki Gyoda and Shuhei Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
  Are Prime Powers*, INTEGERS 26 (2026), Article A91, pp. 1–27, Sections 1.2 and 2.
-/

namespace MetaMathlibExt

/-- **Criterion for a generalized Markov triple.** A triple of natural numbers is a
$k$-generalized Markov triple if and only if its entries are positive and satisfy the
$k$-generalized Markov equation. -/
public theorem isGenMarkovTriple_iff {k a b c : ℕ} :
    IsGenMarkovTriple k a b c ↔ (0 < a ∧ 0 < b ∧ 0 < c ∧
      a ^ 2 + b ^ 2 + c ^ 2 + k * (b * c + c * a + a * b) = (3 + 3 * k) * a * b * c) :=
  Iff.rfl

/-- **Appending a move in the generalized Markov tree.** For every natural number $k$,
path $w$, and direction $d$, the vertex of $MT(k)$ at $w$ followed by $d$ is the Vieta jump
in direction $d$ of the vertex at $w$. -/
public theorem genMarkovTree_append_singleton (k : ℕ) (w : List Bool) (d : Bool) :
    genMarkovTree k (w ++ [d]) = genMarkovVieta k d (genMarkovTree k w) :=
  wideGenMarkovTree_append_singleton k (false :: w) d

end MetaMathlibExt
