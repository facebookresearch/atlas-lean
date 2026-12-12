/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Matrix.EdmondsMatchingTest

/-!
# Edmonds' theorem and the randomized bipartite matching test

The symbolic Edmonds determinant of a bipartite graph is nonzero exactly when the graph has a
perfect matching. With values drawn from a finite set `S` of an integral domain, the
determinant is always zero when there is no perfect matching, and zero with probability at most
`n / |S|` when there is one. The statement combines `edmondsDet_ne_zero_iff`,
`evaluated_edmondsDet_eq_zero_of_no_matching` and `edmondsSingularFraction_le`.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Matrix

/-- **Edmonds' theorem and the randomized bipartite matching test.** Let $G$ be a bipartite
graph whose left and right vertex sets are both indexed by $\{1, \dots, n\}$ (here `Fin n`, with
`adj i j` meaning that $ij$ is an edge), and let $E_G$ be its Edmonds matrix over
$\mathbb{Z}[x_{ij}]$, with $(E_G)_{ij} = x_{ij}$ if $ij$ is an edge and $0$ otherwise. A perfect
matching of $G$ pairs every right vertex $j$ with a left vertex $\sigma(j)$ by a permutation
$\sigma$ using only edges. Then $\det E_G \ne 0$ as a polynomial if and only if $G$ has a
perfect matching. Consequently, if the variables are replaced by values drawn independently and
uniformly from a finite subset $T$ of an integral domain (for example a field or $\mathbb{Z}$),
then: if $G$ has no perfect matching the determinant is always $0$; if $G$ has one, the
determinant is $0$ with probability at most $n/|T|$. The probability is
`edmondsSingularFraction adj T`, the fraction of substitutions in $T^{n^2}$ at which the
determinant vanishes; for empty $T$ it is $0$ and the bound holds trivially.

Source: J. Edmonds, "Systems of Distinct Representatives and Linear Algebra", Journal of
Research of the National Bureau of Standards, Section B 71B(4), 1967; J. T. Schwartz, "Fast
Probabilistic Algorithms for Verification of Polynomial Identities", Journal of the ACM 27(4),
1980; R. Zippel, "Probabilistic Algorithms for Sparse Polynomials", Symbolic and Algebraic
Computation (EUROSAM 1979), LNCS 72, Springer, 1979; R. Motwani and P. Raghavan, "Randomized
Algorithms", Cambridge University Press, 1995. -/
theorem edmonds_matching_test {n : ℕ} (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    {R : Type*} [CommRing R] [IsDomain R] (T : Finset R) :
    ((edmondsMatrix adj).det ≠ 0 ↔ ∃ σ : Equiv.Perm (Fin n), ∀ j, adj (σ j) j) ∧
      ((¬ ∃ σ : Equiv.Perm (Fin n), ∀ j, adj (σ j) j) → ∀ f : Fin n × Fin n → R,
        (_root_.Matrix.of fun i j => if adj i j then f (i, j) else 0).det = 0) ∧
      ((∃ σ : Equiv.Perm (Fin n), ∀ j, adj (σ j) j) →
        edmondsSingularFraction adj T ≤ (n : ℚ≥0) / T.card) := by
  refine ⟨?_, evaluated_edmondsDet_eq_zero_of_no_matching adj, edmondsSingularFraction_le adj T⟩
  rw [← edmondsDet_int]
  exact edmondsDet_ne_zero_iff adj ℤ

end Cslib.Algorithms.Lean.Matrix
