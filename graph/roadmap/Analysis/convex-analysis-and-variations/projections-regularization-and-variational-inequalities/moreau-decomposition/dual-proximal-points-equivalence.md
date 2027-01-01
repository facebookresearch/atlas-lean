# Equivalence for proximal points of dual convex functions

Let $H$ be a real [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md) and let $f,g$ belong to [$\Gamma_0(H)$](gamma-zero.md) and be [Fenchel conjugates](../../optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/fenchel-conj.md) of one another under the Hilbert pairing. For every $x,y,z\in H$, the following equivalence holds, with [proximal points](proximal-point.md):

$$
\bigl(z=x+y\ \land\ f(x)+g(y)=\langle x,y\rangle\bigr)
\iff
\bigl(x=\operatorname{prox}_f(z)\ \land\ y=\operatorname{prox}_g(z)\bigr).
$$

## Depends on

- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [The classes $\Gamma(H)$ and $\Gamma_0(H)$](gamma-zero.md)
- [Fenchel conjugate](../../optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/fenchel-conj.md)
- [Proximal point of a convex function](proximal-point.md)

## Proof depends on

- [Existence and uniqueness of the proximal minimizer](proximal-minimizer-exists-unique.md)

## Sources

- J.-J. Moreau, "Proximité et dualité dans un espace hilbertien", *Bulletin de la Société Mathématique de France* 93 (1965), 273–299, <http://www.numdam.org/item/BSMF_1965__93__273_0/>, §4.a, Proposition and proof, pp. 280–281; §2.b, p. 276 (dual functions).
