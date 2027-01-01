# The proximal point of an indicator is the nearest-point projection

Let $H$ be a real [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md) and let $C\subseteq H$ be nonempty, closed and convex. Let $\psi_C$ be its [indicator function](indicator-function.md), and let $P_C : H\to C$ be the [nearest-point projection](../../../hilbert-spaces/hilbert-projection-theorem/convex-projection.md) onto $C$. For every $z\in H$, the [proximal point](proximal-point.md) satisfies

$$
\operatorname{prox}_{\psi_C}(z)=P_C(z).
$$

## Depends on

- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Indicator function of a subset of a Hilbert space](indicator-function.md)
- [Proximal point of a convex function](proximal-point.md)
- [Nearest-point projection onto a convex set](../../../hilbert-spaces/hilbert-projection-theorem/convex-projection.md)
- [Membership of an indicator function in $\Gamma_0(H)$](indicator-in-gamma-zero.md)

## Proof depends on

- [Existence and uniqueness of the proximal minimizer](proximal-minimizer-exists-unique.md)
- [Nearest points coincide with the convex projection](../../../hilbert-spaces/hilbert-projection-theorem/convex-projection-eq-of-is-nearest-point.md)

## Sources

- J.-J. Moreau, "Proximité et dualité dans un espace hilbertien", *Bulletin de la Société Mathématique de France* 93 (1965), 273–299, <http://www.numdam.org/item/BSMF_1965__93__273_0/>, §3.d, Example, p. 279.
