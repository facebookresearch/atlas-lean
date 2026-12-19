# Symmetrization is a filtered linear isomorphism from the symmetric algebra to the enveloping algebra

Let $\mathfrak{g}$ be a Lie algebra over a field $k$ of characteristic zero. The symmetrization map $\sigma \colon S(\mathfrak{g}) \to U(\mathfrak{g})$,

$$\sigma(y_1 \cdots y_n) = \frac{1}{n!} \sum_{s \in S_n} y_{s(1)} \cdots y_{s(n)},$$

where the sum ranges over permutations of $\{1,\dots,n\}$ and sends $1$ to $1$, commutes with the adjoint action of $\mathfrak g$ and is a filtered linear isomorphism. The source filtration uses degrees up to $n$ in $S(\mathfrak g)$ and products of length up to $n$ in $U(\mathfrak g)$.

The source's proof: the map that $\sigma$ induces on associated graded spaces is the isomorphism $S(\mathfrak{g}) \to \operatorname{gr} U(\mathfrak{g})$ of the Poincaré–Birkhoff–Witt theorem. The filtered statement follows by induction on degree since the filtrations start in degree zero and exhaust the spaces. The adjoint action on both algebras extends the bracket by the derivation rule.

## Depends on

- [Universal enveloping algebra of a Lie algebra](universal-enveloping-algebra.md), for $U(\mathfrak{g})$

- [Poincaré–Birkhoff–Witt theorem: the associated graded of the enveloping algebra is the symmetric algebra](poincare-birkhoff-witt-theorem-graded-form.md)

## Proof depends on

None.

## Sources

- P. Etingof, "Lie groups and Lie algebras", lecture notes, arXiv:2201.09397; read in version 3, <https://arxiv.org/abs/2201.09397v3> (§13.1, the definition of $\sigma$ and Corollary 13.7 with its proof).
