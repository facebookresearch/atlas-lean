# Δ-system lemma for families of finite sets

Let $\kappa$ be an uncountable regular cardinal and let $\mathcal{A}$ be a family of finite sets with $|\mathcal{A}| \ge \kappa$. Then there is $\mathcal{B} \subseteq \mathcal{A}$ with $|\mathcal{B}| = \kappa$ that is a [Δ-system](../is-delta-system.md): there is a set $r$, the root, with $A \cap B = r$ for all distinct $A, B \in \mathcal{B}$.

For $\kappa = \aleph_1$: every uncountable family of finite sets has an uncountable subfamily that is a Δ-system. Regularity cannot be dropped: for every uncountable singular cardinal $\kappa$ there is a family of $\kappa$ two-element subsets of $\kappa$ none of whose subfamilies of size $\kappa$ is a Δ-system.

Monk first treats families of sets of one fixed size $m$, by induction on $m$: either some point lies in $\kappa$ many members, which are removed of that point and handled by the induction hypothesis, or a recursion of length $\kappa$ picks $\kappa$ pairwise disjoint members. A family of size $\kappa$ of finite sets has $\kappa$ members of one size, because $\kappa$ has uncountable cofinality.

## Depends on

- [Δ-system](../is-delta-system.md)

## Sources

- J. D. Monk, *Notes on Set Theory*, lecture notes, University of Colorado Boulder, edition of July 22, 2024, <http://euclid.colorado.edu/~monkd/full.pdf>: Chapter 21, Theorem 21.29 (the Δ-system theorem) with its proof, and Proposition 21.30 (the singular case).
