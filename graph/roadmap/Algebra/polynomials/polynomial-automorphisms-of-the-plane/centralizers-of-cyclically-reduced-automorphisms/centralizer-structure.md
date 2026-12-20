# Centralizer of a cyclically reduced plane automorphism

Let $K$ be a field of characteristic zero whose only roots of unity are $1$ and $-1$. Let $G$ be the group, under composition, of maps $K^2\to K^2$ given by two polynomials over $K$ and admitting a polynomial inverse over $K$.

Let $A$ be the subgroup of affine transformations $v\mapsto Mv+t$, with $M\in\mathrm{GL}_2(K)$ and $t\in K^2$. Let $E$ be the subgroup of elementary transformations

$$
(x,y)\longmapsto (a x+P(y), b y+c),\qquad P\in K[y],\quad a,b\in K^\times,\quad c\in K.
$$

Call an element of $G$ **CR** if it is conjugate in $G$ to no element of $A\cup E$.

Suppose $f\in G$ is CR, and let $C_G(f)=\{s\in G:s\circ f=f\circ s\}$ be its centralizer. Then there are a subgroup $F\le C_G(f)$ of order $1$ or $2$ and a CR element $h\in C_G(f)$, not required to be $f$, generating an infinite cyclic subgroup $\langle h\rangle$, such that $C_G(f)$ is the internal direct product

$$
C_G(f)=F\times\langle h\rangle.
$$

In particular, $C_G(f)$ is abelian.

## Depends on

- [Field](../../../rings-and-fields/field.md) and [Order of an element of a group](../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md), applied to $K^\times$, specify the ground field and the restriction on its elements of finite multiplicative order.
- [Regular functions](../../polynomial-maps-between-affine-spaces/regular-function.md) and [Composition of regular functions](../../polynomial-maps-between-affine-spaces/comp.md) give the polynomial coordinates and the operation used in $G$.
- [Linear groups, their centers and finite orders](../../../../GroupTheory/linear-groups/general-linear-groups/centers-and-orders/README.md) specifies the invertible matrix in $A$, and [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md) supplies $K[y]$ for $E$.
- [Conjugation homomorphism from a group to its automorphism group](../../../../GroupTheory/automorphisms/inner-automorphisms-and-characteristic-subgroups/conjugation-homomorphism-to-the-automorphism-group.md) gives conjugation within $G$.
- [Centralizer of a subset of a group](../../../../GroupTheory/conjugacy-classes/conjugation-and-the-class-equation/centralizer.md) is used with the singleton $\{f\}$.
- [Direct product of two groups](../../../../GroupTheory/group-basics/products-and-standard-examples/direct-product-of-groups.md) and [Cyclic group](../../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md) describe the two factors in the conclusion.

## Proof depends on

- [Amalgamated free product (pushout of groups)](../../../../GroupTheory/free-groups/free-products/amalgamated-free-product.md) gives the construction in the Jung–van der Kulk description of $G$ recalled by Baake–Roberts (§2, pp. 4–6). By Fact 4 (p. 6), the CR elements defined here are exactly Baake–Roberts' CR elements: the conjugates of elements whose normal form in that amalgam is cyclically reduced of positive even length.
- Lemma 1(3) and Proposition 5 (pp. 8–9), together with Lemma 2 (p. 10), control commuting CR elements and the abelian subgroups containing them.
- Theorem 2 (p. 12) allows at most one involution in the centralizer and no other nonidentity element of finite order under the stated field hypotheses.
- Fact 7 and the proof of Corollary 1 (p. 13) use restrictions on powers and normal-form length to obtain a common infinite cyclic factor for the centralizer.

## Expansion

Formalize the centralizer decomposition of Baake–Roberts' Corollary 1 for CR elements over the specified fields.

## Sources

- M. Baake and J. A. G. Roberts, [*Symmetries and reversing symmetries of polynomial automorphisms of the plane*](https://doi.org/10.1088/0951-7715/18/2/017), *Nonlinearity* **18** (2005), no. 2, 791–816. Locators for [arXiv:math/0501151v1](https://arxiv.org/abs/math/0501151v1): polynomial automorphisms and subgroups $A,E$, pp. 3–4; cyclic reduction and Fact 4, p. 6; Theorem 2, p. 12; Fact 7 and Corollary 1 with its proof, p. 13.
