# Rayleigh differences after separating one variable

Let $f\in\mathbb R[z_1,\ldots,z_n]$ be nonzero and multiaffine: its degree in each variable is at most one. Write $\partial_i$ for the formal partial derivative in $z_i$. For $1\le i,j\le n$, the **Rayleigh difference** is the polynomial

$$\Delta_{ij}(f)=(\partial_i f)(\partial_j f)-f\,\partial_i\partial_j f.$$

For **distinct** $i,j$, separate the $i$th variable: $f=h+z_i g$, where $h$ is the specialization at $z_i=0$ and $g=\partial_i f$. Then

$$\Delta_{ij}(f)=g\,\partial_j h-h\,\partial_j g.$$

The expression on the right does not involve $z_i$.

## Depends on

- [Mixed differential operator](../../../polynomials/mixed-partial-derivatives-of-polynomials/mixed-differential.md)

## Proof depends on

- Brändén expands the partial derivatives of $h+z_i g$ by the polynomial product rule at the start of the forward implication of Theorem 5.6, p. 10. For distinct indices, differentiating $z_i$ in $z_j$ contributes zero.

## Expansion

Formalize the separated-variable calculation in Brändén’s proof of Theorem 5.6 (v4, p. 10).

## Related results

- [The mixed differential ignores the order of the indices](../../../polynomials/mixed-partial-derivatives-of-polynomials/mixed-differential-eq-of-perm.md)

## Sources

- Petter Brändén, [*Polynomials with the half-plane property and matroid theory*](https://doi.org/10.1016/j.aim.2007.05.011), *Advances in Mathematics* 216 (2007). Locators refer to [arXiv:math/0605678v4](https://arxiv.org/abs/math/0605678v4), the version read: §5, definition immediately before Theorem 5.6, p. 9, and the first calculation in its proof, p. 10, for distinct indices.
