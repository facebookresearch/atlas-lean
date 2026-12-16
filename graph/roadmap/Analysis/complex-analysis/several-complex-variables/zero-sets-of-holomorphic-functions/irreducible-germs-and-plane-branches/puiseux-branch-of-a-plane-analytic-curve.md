# A plane analytic curve admits a holomorphic branch after a power substitution

In coordinates $(z,w)\in\mathbb C^2$, let a holomorphic map $f$ from a neighborhood of $(0,0)$ to $\mathbb C^\ell$ cut out an analytic curve germ of dimension one there. Dimension one means that, near the origin, the largest complex dimension of a regular point of the set is one; a regular point of dimension $k$ is one near which, after permuting coordinates, the set is the graph of a holomorphic map of $k$ complex variables. Assume $w\mapsto f(0,w)$ has an isolated zero at $w=0$. Then for some positive integer $k$ and some holomorphic $g$ near $0\in\mathbb C$, with $g(0)=0$,

$$f(\xi^k,g(\xi))=0\quad\text{for all sufficiently small }\xi.$$

The equations defining the curve need not be polynomial. The conclusion gives a branch; it does not prescribe $k$ or assert bijectivity onto a neighborhood in the whole curve.

## Depends on

- [Reducibility and irreducibility of an analytic set germ](reducibility-of-an-analytic-set-germ.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Finite irreducible decomposition of an analytic germ](finite-irreducible-decomposition.md): select an irreducible one-dimensional component through the origin before continuing its local sheets.
- [Order of an element of a group](../../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md): Continuation permutes finitely many sheets. Lebl chooses a positive power for which that permutation is the identity (Theorem 6.7.6, p. 195); the link defines its order.
- [Riemann's theorem on removable singularities: a function holomorphic on an open set except at one point, and bounded there, extends holomorphically across that point](../../../cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/riemann-removable-singularity.md): the chosen branch stays in a bounded vertical neighborhood and the isolated central fiber is zero, so the puncture is removable with value zero.
- [Finite-sheeted projection of an irreducible plane curve germ](finite-sheeted-projection-of-a-plane-curve-germ.md)
- [A power substitution glues a holomorphic sheet over a punctured disc](power-substitution-glues-a-holomorphic-sheet.md)

## Expansion


The finite-sheet projection supplies the covering over the punctured disc, and sector gluing produces a holomorphic branch on the punctured parameter disc. The remaining proof inputs are the codimension-one derivation of the projection theorem (Lebl, §6.7, Exercise 6.7.4, p. 194) and the one-sheet result applied to each component of the covering over the simply connected slit disc.

## Related topics

- [Newton–Puiseux expansion at an algebraic singularity](../../../../../Combinatorics/elementary-enumeration/analytic-combinatorics/singularity-analysis/algebraic-singularities/newton-puiseux-expansion-at-an-algebraic-singularity.md): that page assumes a branch of a complex algebraic function and gives a convergent expansion on a slit disc, not the branch existence asserted here.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §6.7, plane-curve case of Theorem 6.7.6 and proof, p. 195; Figure 6.9, p. 196. The stronger bijectivity assertion in Exercise 6.7.5 is not part of this statement.
