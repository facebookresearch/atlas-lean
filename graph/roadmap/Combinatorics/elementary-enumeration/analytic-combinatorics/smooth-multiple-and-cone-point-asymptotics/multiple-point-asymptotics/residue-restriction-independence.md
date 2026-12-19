# Independence of the residue from the solution of the wedge equation

Let $\omega=P\,dz/(Q_1\cdots Q_k)$ have an ordered transverse simple pole at $p\in(\mathbb C^*)^d$, with $2\le k<d$. Thus $P,Q_j$ are holomorphic near $p$, the $Q_j$ vanish there with independent differentials, and none divides the germ of $P$. Write $dz=dz_1\wedge\cdots\wedge dz_d$.

Take a neighbourhood $D$ of $p$ on which $P,Q_1,\ldots,Q_k$ are all holomorphic and the differentials $dQ_1,\ldots,dQ_k$ remain independent. Put $S=D\cap\{Q_1=\cdots=Q_k=0\}$ and write $\iota:S\hookrightarrow D$ for the inclusion. Let $\theta$ and $\theta'$ be holomorphic $(d-k)$-forms on $D$ satisfying

$$
dQ_1\wedge\cdots\wedge dQ_k\wedge\theta
=P\,dz
=dQ_1\wedge\cdots\wedge dQ_k\wedge\theta'.
$$

Then $\iota^*\theta=\iota^*\theta'$ on $S$. The assertion concerns pullbacks, not equality as ambient forms.

## Depends on

- [An ordered transverse simple pole and its stratum](ordered-simple-pole-data.md)
- [Holomorphic forms](../../../../../AlgebraicGeometry/not-yet-classified/holomorphic-de-rham/holomorphic-forms.md)
- [Ordered wedge of linear forms](../../../../../LinearAlgebra/multilinear-algebra/exterior-powers-exterior-algebras-and-alternating-maps/exterior-products-of-alternating-maps/wedge-prod.md)
- [Wedge of two alternating forms](../../../../../LinearAlgebra/multilinear-algebra/exterior-powers-exterior-algebras-and-alternating-maps/exterior-products-of-alternating-maps/wedge-fin.md)

## Proof depends on

- [Testing restriction to a transverse zero set by wedging with the normal differentials](restriction-by-normal-wedge.md)
- [Additivity in the second factor of a wedge product](../../../../../LinearAlgebra/multilinear-algebra/exterior-powers-exterior-algebras-and-alternating-maps/exterior-products-of-alternating-maps/wedge-fin-add.md)

## Sources

- R. Pemantle, M. C. Wilson and S. Melczer, [*Analytic Combinatorics in Several Variables*](https://doi.org/10.1017/9781108874144), expanded second edition, Cambridge University Press (2024). Locations in the [authors’ 2023 PDF, not the print edition](https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=511): Appendix C, local representation on p. 510, Theorem C.17(i), equation (C.2.7) and its proof, pp. 511–512; Appendix A, Exercises A.17–A.18, p. 480.
