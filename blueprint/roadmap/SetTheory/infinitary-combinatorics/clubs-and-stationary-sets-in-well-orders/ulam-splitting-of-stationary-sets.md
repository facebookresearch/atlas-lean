# Ulam's splitting of stationary subsets of a successor cardinal

Let $\lambda$ be an infinite cardinal and let $S$ be a [stationary](is-stationary.md) subset of the successor cardinal $\lambda^+$. Then $S$ is the union of $\lambda^+$ pairwise disjoint stationary subsets of $\lambda^+$.

The proof uses an Ulam matrix. Fix injections $f_\rho : \rho \to \lambda$ for $\rho < \lambda^+$ and put $A^\xi_\alpha = \{\rho \in S : \rho > \alpha,\ f_\rho(\alpha) = \xi\}$ for $\xi < \lambda$ and $\alpha < \lambda^+$. For fixed $\xi$ the sets $A^\xi_\alpha$ are pairwise disjoint, and for fixed $\alpha$ the sets $A^\xi_\alpha$ cover $S \setminus (\alpha + 1)$. Since the union of at most $\lambda$ nonstationary subsets of $\lambda^+$ is nonstationary, for each $\alpha$ some $A^{h(\alpha)}_\alpha$ is stationary, and a single $\xi$ equals $h(\alpha)$ for $\lambda^+$ many $\alpha$. Monk proves the theorem for every family $I$ of subsets of $\lambda^+$ that contains the singletons, is closed under subsets and unions of at most $\lambda$ members, and does not contain $S$; the nonstationary sets form such a family. He also shows that a weakly inaccessible cardinal is the union of as many pairwise disjoint stationary subsets as its cardinality. That every stationary subset of every regular uncountable cardinal $\kappa$ splits into $\kappa$ disjoint stationary subsets is Solovay's extension of the theorem, which Hamkins, Kirmayer and Perlmutter cite as the Ulam–Solovay stationary partition theorem.

## Depends on

- [Stationary set](is-stationary.md)

## Proof depends on

- [Intersections of fewer than cofinality many clubs](intersection-of-few-clubs.md), for the union of at most $\lambda$ nonstationary subsets of $\lambda^+$

## Sources

- J. D. Monk, *Notes on Set Theory*, lecture notes, University of Colorado Boulder, edition of July 22, 2024, <http://euclid.colorado.edu/~monkd/full.pdf>: Chapter 23, the definition of the Ulam matrix, Theorem 23.11 (Ulam) and Theorem 23.12 with their proofs.
- P. Koepke, *Set Theory*, lecture notes, University of Bonn, winter semester 2018/19, <https://www.math.uni-bonn.de/ag/logik/teaching/2018WS/set_theory/current_scriptum.pdf>: Section 16, Theorem 148, with a proof through Fodor's lemma.
- J. D. Hamkins, G. Kirmayer and N. L. Perlmutter, *Generalizations of the Kunen inconsistency*, arXiv:1106.1951v2 (2012), <https://arxiv.org/abs/1106.1951>: Section 2, the paragraph before Theorem 5 (the general statement and its attribution to Ulam and Solovay).
