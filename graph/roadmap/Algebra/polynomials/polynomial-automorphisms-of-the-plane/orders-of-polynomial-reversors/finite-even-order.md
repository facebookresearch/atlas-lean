# Finite even order of a polynomial reversor

Let $G$ be the group, under composition, of polynomial maps $\mathbb C^2\to\mathbb C^2$ that have polynomial inverses. Suppose $g\in G$ is not conjugate in $G$ to either of the following:

- an affine map $z\mapsto Az+b$, with $A$ an invertible complex $2\times2$ matrix and $b\in\mathbb C^2$;
- an elementary triangular map $(x,y)\mapsto(\alpha x+p(y),\beta y+\eta)$, with $p\in\mathbb C[y]$, $\alpha,\beta,\eta\in\mathbb C$ and $\alpha\beta\ne0$.

Then every $R\in G$ satisfying

$$R^{-1}\circ g\circ R=g^{-1}$$

has finite even order: the least positive integer $m$ with $R^m=\mathrm{id}$ under composition exists and is even. If both $g$ and $R$ have real coefficients, the order of $R$ is either $2$ or $4$.

## Depends on

- [Polynomial automorphisms of ℂ²](../../../../Dynamics/complex-dynamics/wandering-domains-in-higher-dimensional-complex/is-polynomial-automorphism.md), for the group $G$ of polynomial maps of $\mathbb C^2$ with polynomial inverses, to which $g$ and $R$ belong.
- [Regular functions](../../polynomial-maps-between-affine-spaces/regular-function.md), for the two polynomial coordinates of a plane map.
- [Composition of regular functions](../../polynomial-maps-between-affine-spaces/comp.md), for composition and a two-sided polynomial inverse.
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md), here over $\mathbb C$, for the triangular coordinate $p(y)$.
- [Linear groups, their centers and finite orders](../../../../GroupTheory/linear-groups/general-linear-groups/centers-and-orders/README.md), for the description of $\mathrm{GL}_2(\mathbb C)$ as the group of invertible complex $2\times2$ matrices.
- [Conjugation homomorphism from a group to its automorphism group](../../../../GroupTheory/automorphisms/inner-automorphisms-and-characteristic-subgroups/conjugation-homomorphism-to-the-automorphism-group.md), applied within $G$ to the exclusions and the reversor equation.
- [Order of an element of a group](../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md), here for a reversor under composition.

## Proof depends on

- [Amalgamated free product (pushout of groups)](../../../../GroupTheory/free-groups/free-products/amalgamated-free-product.md), for the group construction in Jung’s decomposition of $G$ recalled by Gómez–Meiss in §2.1. The factors are the affine and elementary subgroups, amalgamated over their intersection.
- [The integer powers of a group element that equal the identity are the multiples of its order](../../../../GroupTheory/orders-and-spectra/element-order-divides-exponent.md), to read the order of the square of the reversor from its diagonal entries in the normalized calculation.
- Gómez–Meiss, Lemma 10 and the proof of Theorem 11 (pp. 985–986): normalizing the reversor by a power of $g$ preserves its square, and no odd power of a reversor is the identity, since $g\ne g^{-1}$ (§§2.1–2.2); hence the order is twice the order of the normalized square.

## Expansion

Use the generalized Hénon normal form of Friedland–Milnor as recalled in Gómez–Meiss, Theorem 5, and the reduction to affine or elementary reversors in Lemma 10. In the proof of Theorem 11, equation (34) supplies diagonal multipliers of a common finite order for the square of the normalized reversor. In the real case the multipliers are $1$ or $-1$.

## Related results

- [Negation of Mazur–Orlicz Problem 79 for the plane, as a statement](../mazur-orlicz79-refuted.md), for a nonaffine triangular automorphism. Such a map still belongs to an excluded class here.

## Sources

- A. Gómez and J. D. Meiss, [*Reversors and symmetries for polynomial automorphisms of the complex plane*](https://doi.org/10.1088/0951-7715/17/3/012), *Nonlinearity* **17** (2004), 975–1000. Locators refer to the [author-hosted copy of the published article](https://amath.colorado.edu/faculty/jdm/papers/Reversors.pdf): equation (3), p. 976, for the reversor; §§2.1–2.2, pp. 978–979, for the two excluded conjugacy classes; §4.2, Theorem 11 and its proof, p. 986. The normal-form inputs are Theorem 5, p. 980, and Lemma 10, p. 985.
