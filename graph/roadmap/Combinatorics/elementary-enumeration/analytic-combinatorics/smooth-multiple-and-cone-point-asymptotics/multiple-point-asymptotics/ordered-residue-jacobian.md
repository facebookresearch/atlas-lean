# The complex Jacobian formula for the ordered residue on a transverse stratum

Let $\omega=P\,dz/(Q_1\cdots Q_k)$ have an ordered transverse simple pole at $p\in(\mathbb C^*)^d$, with $2\le k<d$. Thus $P,Q_j$ are holomorphic near $p$, the $Q_j$ vanish there with independent differentials, and none divides the germ of $P$. Write $dz=dz_1\wedge\cdots\wedge dz_d$.

Choose distinct indices $\pi_1,\ldots,\pi_{d-k}$ in an order such that

$$
\Psi(z)=(Q_1(z),\ldots,Q_k(z),z_{\pi_1}-p_{\pi_1},\ldots,z_{\pi_{d-k}}-p_{\pi_{d-k}})
$$

is a holomorphic coordinate chart on a neighbourhood $D$ of $p$ chosen inside a common domain of holomorphy of $P,Q_1,\ldots,Q_k$. The complex Jacobian $J_\Psi$ has rows in this component order and columns in the order $z_1,\ldots,z_d$.

Put $S=D\cap\{Q_1=\cdots=Q_k=0\}$ with inclusion $\iota:S\hookrightarrow D$. The ordered residue is the common pullback of the holomorphic $(d-k)$-forms $\theta$ satisfying $dQ_1\wedge\cdots\wedge dQ_k\wedge\theta=P\,dz$. It is given by

$$
\operatorname{Res}_{(Q_1,\ldots,Q_k)}(\omega)
=\iota^*\!\left(\frac{P}{\det J_\Psi}\,dz_{\pi_1}\wedge\cdots\wedge dz_{\pi_{d-k}}\right).
$$

The denominator is the complex determinant itself, not its absolute value.

## Depends on

- [An ordered transverse simple pole and its stratum](ordered-simple-pole-data.md)
- [Mixed coordinates for transverse divisors](mixed-coordinates-for-transverse-divisors.md)
- [Holomorphic forms](../../../../../AlgebraicGeometry/not-yet-classified/holomorphic-de-rham/holomorphic-forms.md)
- [Ordered wedge of linear forms](../../../../../LinearAlgebra/multilinear-algebra/exterior-powers-exterior-algebras-and-alternating-maps/exterior-products-of-alternating-maps/wedge-prod.md)
- [Wedge of two alternating forms](../../../../../LinearAlgebra/multilinear-algebra/exterior-powers-exterior-algebras-and-alternating-maps/exterior-products-of-alternating-maps/wedge-fin.md)

## Proof depends on

- [A holomorphic solution of the transverse wedge equation](transverse-wedge-representative.md)
- [Independence of the residue from the solution of the wedge equation](residue-restriction-independence.md)

## Sources

- R. Pemantle, M. C. Wilson and S. Melczer, [*Analytic Combinatorics in Several Variables*](https://doi.org/10.1017/9781108874144), expanded second edition, Cambridge University Press (2024). Locations in the [authors’ 2023 PDF, not the print edition](https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=511): Appendix C, §C.2.3, local representation on p. 510, Theorem C.17(i)–(ii), equations (C.2.6)–(C.2.8) and the proof, pp. 511–512.
