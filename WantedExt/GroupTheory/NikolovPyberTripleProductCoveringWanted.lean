/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.MinimalNontrivialRepresentationDegree
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Nikolov–Pyber triple-product covering theorem

In a finite group whose nontrivial complex representations all have large dimension, three
subsets whose sizes have a large enough product multiply to the whole group.

## References

* [N. Nikolov and L. Pyber, *Product decompositions of quasirandom groups and a Jordan type
  theorem*][nikolov2007product]
-/

@[expose] public section

open scoped Pointwise

universe u

namespace MathlibExt.GroupTheory.NikolovPyberTripleProductCoveringWanted

open MathlibExt.GroupTheory.MinimalNontrivialRepresentationDegreeWanted

/-- **Nikolov–Pyber triple-product covering theorem for quasirandom groups.** Let $G$ be a finite
group with $|G| \ge 2$, and let $D(G)$ be the least dimension of a nontrivial complex
representation of $G$, so that $D(G) \ge 1$. If subsets $A, B, C \subseteq G$ satisfy
$|A|\,|B|\,|C| > |G|^3 / D(G)$, then every element of $G$ is a product $abc$ with $a \in A$,
$b \in B$ and $c \in C$, that is, $ABC = G$. In particular, every subset $A \subseteq G$ with
$|A| > |G| / D(G)^{1/3}$ satisfies $A^3 = AAA = G$.

Source: [N. Nikolov and L. Pyber, *Product decompositions of quasirandom groups and a Jordan type
theorem* (Corollary 1, p. 2)][nikolov2007product]. -/
public theorem_wanted nikolov_pyber_triple_product_covering (G : Type u) [Group G] [Finite G]
    (hG : 2 ≤ Nat.card G) :
    (∀ A B C : Set G,
      (Nat.card G : ℝ) ^ 3 / (minimalNontrivialRepresentationDegree G hG : ℕ) <
          (Nat.card A : ℝ) * Nat.card B * Nat.card C →
        A * B * C = Set.univ) ∧
    ∀ A : Set G,
      (Nat.card G : ℝ) / ((minimalNontrivialRepresentationDegree G hG : ℕ) : ℝ) ^ ((1 : ℝ) / 3) <
          Nat.card A →
        A * A * A = Set.univ

end MathlibExt.GroupTheory.NikolovPyberTripleProductCoveringWanted
