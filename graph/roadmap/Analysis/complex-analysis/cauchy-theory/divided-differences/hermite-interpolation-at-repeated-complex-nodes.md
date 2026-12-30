# Hermite interpolation at complex nodes with repetitions: exactly one polynomial of degree less than m matches a function holomorphic near the nodes

Let $U\subseteq\mathbb C$ be open and let $f:U\to\mathbb C$ be complex differentiable at every point of $U$, so that its complex derivatives $f^{(i)}$ of all orders exist on $U$. Let $m\ge1$ and let $z_1,\dots,z_m\in U$, with repetitions allowed. For a node $c$ write $k_c$ for the number of indices $i$ with $z_i=c$. A polynomial $P$ with complex coefficients *interpolates $f$ at the nodes in the Hermite sense* when

$$
P^{(i)}(c)=f^{(i)}(c)\qquad\text{for every node }c\text{ and every }0\le i<k_c,
$$

where $P^{(0)}=P$, $f^{(0)}=f$ and the derivatives are complex derivatives.

**Theorem.** There is exactly one polynomial $P$ with complex coefficients of degree less than $m$ (the zero polynomial included) that interpolates $f$ at $z_1,\dots,z_m$ in the Hermite sense.

The conditions, and hence $P$, depend only on the nodes counted with multiplicity, not on their order. For distinct nodes they are the values $P(z_i)=f(z_i)$; a node occurring $k$ times prescribes the value and the derivatives through order $k-1$. There are exactly $m$ conditions in total.

## Depends on

- [Holomorphic function](../cauchy-riemann-equations/holomorphic-function.md)
- [Holomorphic functions are infinitely differentiable](../cauchy-integral-theorem-and-formula/holomorphic-is-infinitely-differentiable.md), applied on a disc about each node, so that the derivatives in the conditions exist.

## Proof depends on

- [Root multiplicity of a polynomial](../../../../Algebra/zeros-of-polynomials/subspace-polynomials-over-finite-fields/root-multiplicity.md) and [Root multiplicity after formal differentiation](../../../../Algebra/zeros-of-polynomials/taylor-expansion-and-double-roots/root-multiplicity-after-formal-differentiation.md): a complex polynomial whose value and derivatives through order $k-1$ vanish at $c$ has a root of multiplicity at least $k$ at $c$.
- [A polynomial over an integral domain has at most as many roots as its degree](../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md), counted with multiplicity, for uniqueness.
- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md), for existence: an injective linear map from the $m$-dimensional space of polynomials of degree less than $m$ to $\mathbb C^m$ is onto.
- [Evaluating the formal derivative](../../../calculus-in-normed-spaces/frechet-derivatives/differentiation-of-polynomial-functions/evaluating-the-formal-derivative.md), applied repeatedly: the complex derivatives of a polynomial function are the values of its formal derivatives, so the Hermite conditions on a polynomial are conditions on its formal derivatives.

## Expansion

- Formalize the theorem.

## Sources

- Derived here.
