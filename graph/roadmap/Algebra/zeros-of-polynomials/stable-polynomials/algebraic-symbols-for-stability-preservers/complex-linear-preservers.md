# Complex-linear maps preserving stability

Let $n\ge1$ and fix nonnegative integers $\kappa_1,\ldots,\kappa_n$. In the complex polynomial ring in $z=(z_1,\ldots,z_n)$, let $V_\kappa$ be the subspace spanned by $z^\alpha=\prod_j z_j^{\alpha_j}$ with $0\le\alpha_j\le\kappa_j$ for every $j$. Thus the bounds apply separately to the variables, not to the total degree. Let $T:V_\kappa\to\mathbb C[z_1,\ldots,z_n]$ be complex-linear.

Write $H=\{u\in\mathbb C:\operatorname{Im}u>0\}$. A polynomial in $r$ variables is *stable* if it is nonzero at every point of $H^r$. The map $T$ preserves stability if the image of each stable input is stable or is the zero polynomial.

Introduce independent variables $w=(w_1,\ldots,w_n)$. The *algebraic symbol* of $T$ is obtained by applying $T$ in the $z$ variables only:

$$G_T(z,w)=T_z\!\left[\prod_{j=1}^n(z_j+w_j)^{\kappa_j}\right]
=\sum_{0\le\alpha\le\kappa}\left(\prod_{j=1}^n\binom{\kappa_j}{\alpha_j}\right)T(z^\alpha)\prod_{j=1}^nw_j^{\kappa_j-\alpha_j}.$$

Then $T$ preserves stability if and only if at least one of the following holds:

- Its range has complex dimension at most one, and there are a complex-linear functional $\ell:V_\kappa\to\mathbb C$ and a fixed stable complex polynomial $P$ such that $T(f)=\ell(f)P$ for every $f\in V_\kappa$.
- The polynomial $G_T(z,w)$ is stable in all $2n$ variables.

The first alternative includes the zero map: one may take $\ell=0$ and $P=1$. The zero polynomial itself is not stable.

## Depends on

- [Stable polynomials](../is-stable.md), for nonvanishing on the open upper half-plane in every coordinate.
- [Linear map](../../../modules/linear-map.md), for the map on polynomials and the scalar-valued linear functionals.
- [Range of a linear map as a subspace of its target](../../../modules/range-linear-map.md), for the image space.
- [Dimension of a finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md), for the dimension of that image over the coefficient field.

## Proof depends on

- Borcea–Brändén, Lemmas 2.1–2.2 (pp. 9–10), Proposition 2.4 and Lemma 2.5 (p. 11): the multiaffine symbol criterion and its passage to higher degrees by polarization. The authors give the Lieb–Sokal input in Lemma 2.1 and the Grace–Walsh–Szegő coincidence theorem as Theorem 2.3.
- Borcea–Brändén, Lemmas 3.1 and 3.2(ii), pp. 12–13: perturbation of the translated product and the dimension bound on a complex space all of whose nonzero members are stable.
- [A stable algebraic symbol suffices for multiaffine inputs](multiaffine-symbol-sufficiency.md)
- [Algebraic symbols commute with operator polarization](symbol-of-polarized-operator.md)
- [Small perturbations of a translated product preserve stability](translated-product-perturbation.md)
- [Dimension bound for complex spaces of stable polynomials](complex-stable-subspace-dimension.md)

## Expansion

The multiaffine symbol criterion and the polarization identity reduce sufficiency to the multiaffine case. For necessity, perturbing a translated product that the map sends to zero forces every nonzero image to be stable, and the dimension bound then gives the rank-at-most-one alternative. Formalize the coefficientwise symbol, supply the Lieb–Sokal and Hurwitz steps in the multiaffine argument and the stability of polarization and diagonal projection, and assemble the equivalence with zero outputs kept distinct from stable symbols.

## Related results

- [Subtracting a partial derivative preserves stability](../sub-pderiv.md), a particular complex stability preserver.

## Sources

- Julius Borcea and Petter Brändén, [*The Lee–Yang and Pólya–Schur programs. I. Linear operators preserving stability*](https://doi.org/10.1007/s00222-009-0189-3), *Inventiones Mathematicae* **177** (2009), no. 3, 541–569. Locators in the authors’ [arXiv:0809.0401v3](https://arxiv.org/pdf/0809.0401v3): preservation convention and degree bounds, p. 2; upper half-plane and algebraic symbol, pp. 3–4; Theorem 1.1, p. 4; proof in §§2–3, pp. 9–13.
