# Ordered residue form on a transverse stratum

Let $2\le k<d$, let $p\in(\mathbb C^*)^d$, and let $Q_1,\ldots,Q_k$ be ordered holomorphic functions vanishing at $p$ with linearly independent differentials there. Write $dz=dz_1\wedge\cdots\wedge dz_d$. Suppose the meromorphic form $\omega=P\,dz/(Q_1\cdots Q_k)$, with $P$ holomorphic near $p$, has pole order exactly one on each sheet: no $Q_j$ divides the germ of $P$ at $p$.

Choose $d-k$ distinct coordinate indices, in an order $\pi=(\pi_1,\ldots,\pi_{d-k})$, such that $\Psi=(Q_1,\ldots,Q_k,z_{\pi_1}-p_{\pi_1},\ldots,z_{\pi_{d-k}}-p_{\pi_{d-k}})$ is a holomorphic chart on a neighbourhood $D$ of $p$. Put $S=\{Q_1=\cdots=Q_k=0\}\cap D$, with inclusion $\iota:S\hookrightarrow D$. Let $J_\Psi$ have the components of $\Psi$ as its row labels and $z_1,\ldots,z_d$ as its column labels, in those orders.

Locally there exists a holomorphic $(d-k)$-form $\theta$ on $D$ satisfying

$$
dQ_1\wedge\cdots\wedge dQ_k\wedge\theta=P\,dz.
$$

All such solutions have the same pullback to $S$. This common form, the residue of $\omega$ for the specified sheet order, is

$$
\iota^*\theta=\iota^*\!\left(\frac{P}{\det J_\Psi}\,dz_{\pi_1}\wedge\cdots\wedge dz_{\pi_{d-k}}\right).
$$

The determinant is the complex Jacobian determinant, not its modulus. Interchanging two sheet labels with the tangential list fixed negates the residue form.

## Depends on

- [Mixed coordinates for transverse divisors](mixed-coordinates-for-transverse-divisors.md)
- [Holomorphic Forms](../../../../../AlgebraicGeometry/not-yet-classified/holomorphic-de-rham/holomorphic-forms.md)
- [Wedge Prod](../../../../../LinearAlgebra/multilinear-algebra/exterior-powers-exterior-algebras-and-alternating-maps/exterior-products-of-alternating-maps/wedge-prod.md)
- [Wedge Fin](../../../../../LinearAlgebra/multilinear-algebra/exterior-powers-exterior-algebras-and-alternating-maps/exterior-products-of-alternating-maps/wedge-fin.md)

## Proof depends on

- [Wedge products of linear forms are determinants](../../../../../LinearAlgebra/multilinear-algebra/exterior-powers-exterior-algebras-and-alternating-maps/exterior-products-of-alternating-maps/wedge-prod-apply.md)

## Expansion

Prerequisite: the restriction test for a $(d-k)$-form on the common kernel of $k$ independent complex differentials (PWM, Appendix A, Exercises A.17–A.18, p. 480 of the linked authors’ PDF).

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024. Page numbers follow the linked authors’ PDF. Appendix C, §C.2.3: pole order following Definition C.14 (p. 510); chart (C.2.6) and Theorem C.17(i)–(ii), (C.2.7)–(C.2.8), with proof (pp. 511–512); sheet-order sign in the remark on p. 513. [Public author copy, p. 511](https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=511).
