# Normalized factors and the degree of a plane polynomial automorphism

Let $K$ be any field. Write a $K$-algebra automorphism $\varphi$ of $K[x,y]$ as the pair $(\varphi(x),\varphi(y))$, and take its degree to be the larger of the two total degrees. Composition acts on polynomials: $(\alpha\circ\beta)(w)=\alpha(\beta(w))$ for $w\in K[x,y]$.

Every such $\varphi$ has a unique expression

$$\varphi=\alpha_1\circ\beta_1\circ\cdots\circ\alpha_k\circ\beta_k\circ\lambda$$

with these conventions:

- $\lambda$ is affine: its two entries are affine linear polynomials whose linear parts form an invertible matrix over $K$.
- Each $\alpha_i$ is either the identity or $(y,x+a_i y)$ for some $a_i\in K$. Only $\alpha_1$ may be the identity.
- Each $\beta_i=(x+h_i(y),y)$, where $h_i$ is a nonzero element of $y^2K[y]$: it has neither a constant nor a linear term.

If $n_i=\deg h_i$, then $\deg\varphi=n_1\cdots n_k$. For $k=0$ the expression is just $\lambda$, of degree one.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md), for the shear polynomials in $K[y]$ and the iterated polynomial ring $K[x][y]$.

## Proof depends on

- [Amalgamated free product (pushout of groups)](../../../../GroupTheory/free-groups/free-products/amalgamated-free-product.md), for the group construction used in the Jung–van der Kulk description.
- [Equality criterion for left cosets of a subgroup](../../../../GroupTheory/group-basics/left-coset-equality-criterion.md), for checking representatives modulo the intersection of the affine and triangular subgroups.

The proof uses the Jung–van der Kulk description of the plane automorphism group recalled by Drensky–Yu (pp. 1–2), the reduced-word lemma for the amalgam (Lemma 1.1), and the leading homogeneous terms in Proposition 1.2.

## Expansion

Formalize the normalized representatives and the induction on leading terms in Drensky–Yu, Proposition 1.2 (pp. 4–6).

## Related results

- [Negation of Mazur–Orlicz Problem 79 for the plane, as a statement](../mazur-orlicz79-refuted.md), for a triangular polynomial automorphism over the reals.

## Sources

- Vesselin Drensky and Jie-Tai Yu, [*Automorphisms of polynomial algebras and Dirichlet series*](https://arxiv.org/pdf/0806.0681v2), arXiv:0806.0681v2 (27 June 2008), Proposition 1.2 and its proof, pp. 4–6, based on the Jung–van der Kulk theorem as recalled on pp. 1–2. Published in *Journal of Algebra* 321 (2009), 292–302.
