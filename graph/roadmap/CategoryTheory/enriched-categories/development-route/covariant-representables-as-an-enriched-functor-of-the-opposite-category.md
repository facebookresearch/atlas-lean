# Covariant representables as an enriched functor of the opposite category

Let $V$ be a complete and cocomplete symmetric monoidal closed category. For each object $X$, write $[X,-]_V$ for the right adjoint to $X\otimes -$. Let $A$ be a small $V$-category and $[A,V]$ its enriched category of $V$-valued functors.

The **functor of covariant representables** is the $V$-functor

$$
R:A^{\mathrm{op}}\longrightarrow [A,V],\qquad a\longmapsto R_a=A(a,-).
$$

For objects $a,b$ of $A$, its map on hom objects is precomposition:

$$
A(b,a)\longrightarrow [A,V](R_a,R_b)
=\int_{x\in A}[A(a,x),A(b,x)]_V.
$$

For each $x$, the component at the end projection is the transpose of

$$
A(a,x)\otimes A(b,a)\xrightarrow{\ \sigma\ }
A(b,a)\otimes A(a,x)\xrightarrow{\ \mathrm{comp}\ } A(b,x),
$$

where $\sigma$ is the symmetry of $V$ and $\mathrm{comp}$ is composition in $A$. Thus the representable is covariant in $x$ and contravariant in $a$.

## Depends on

- [Categories enriched in a monoidal category: definition](../categories-enriched-in-a-monoidal-category/statement.md)
- [Braiding a monoidal category](../../monoidal-categories/braided-and-symmetric-monoidal-categories/braiding-a-monoidal-category/statement.md)
- [Monoidal closed category](../../monoidal-categories/closed-monoidal-categories/monoidal-closed-category.md)
- [Self-enrichment by internal homs: definition](../transport-and-change-of-base/self-enrichment-by-internal-homs/statement.md)
- [Covariant Representable](../enriched-natural-transformations-and-yoneda/representable/covariant-representable.md)
- [Enriched categories and full functor mapping objects](enriched-functor-mapping.md)

## Proof depends on

- [Representable uncurry](../enriched-natural-transformations-and-yoneda/graded-yoneda/representable-uncurry.md): the action of $R_a$ is composition.
- [Uncurry e Comp](../enriched-natural-transformations-and-yoneda/graded-yoneda/uncurry-e-comp.md): composition in the self-enrichment after transposition.

## Sources

The construction of the functor on hom objects is derived here.

- G. M. Kelly, [*Basic Concepts of Enriched Category Theory*](https://tac.mta.ca/tac/reprints/articles/10/tr10.pdf), Cambridge University Press, 1982; published TAC reprint (2005), Section 2.4, equation (2.31), Section 3.1, equations (3.1), (3.5) and (3.10), and Sections 4.1–4.4, including Theorem 4.50 (not read; unverified).
