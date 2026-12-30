# Enriched weighted colimits as coends

Let $V$ be a complete and cocomplete symmetric monoidal closed category,
$A$ a small $V$-category and $C$ a $V$-category. For $V$-functors
$W:A^{\mathrm{op}}\to V$ and $F:A\to C$, a colimit of $F$ with weight $W$
is an object $W\star F$ of $C$ with an isomorphism in $V$,

$$
C(W\star F,c)\cong [A^{\mathrm{op}},V](W,C(F-,c)),
$$

$V$-natural in $c\in C$. The right side is a hom object of the enriched
functor category. The colimit is covariant in both $W$ and $F$, so the
comparison for chosen colimits is $V$-natural contravariantly in both.

Suppose $C$ has tensors $v\odot y$, characterized by the $V$-natural
isomorphism $C(v\odot y,c)\cong[v,C(y,c)]_V$ for $v\in V$ and $y,c\in C$,
where $[-,-]_V$ is the internal hom. If the enriched coend of the bifunctor
$(a,b)\mapsto W(a)\odot F(b)$ exists, it gives this colimit:

$$
W\star F\cong\int^{a\in A} W(a)\odot F(a).
$$

Here an enriched coend has a cowedge that each $C(-,c)$ sends to an end in $V$.

## Depends on

- [Enriched functor categories and their hom objects](enriched-functor-mapping.md)
- [Self-enrichment by internal homs](../transport-and-change-of-base/self-enrichment-by-internal-homs/statement.md)
- [Contravariant enriched representables](../enriched-natural-transformations-and-yoneda/representable/contravariant-representable.md)

## Proof depends on

- [The end formula for enriched weighted limits](enriched-weighted-limits.md)

## Expansion

- Tensors in an arbitrary $V$-category and their two covariant actions.
- Enriched coends and their universal cowedges in $C$.
- The weighted-colimit functor on pairs of weights and diagrams admitting colimits.

## Sources

- G. M. Kelly, [*Basic Concepts of Enriched Category Theory*](https://tac.mta.ca/tac/reprints/articles/10/tr10.pdf), Cambridge University Press, 1982; published TAC reprint (2005), Section 2.4, equation (2.31), Section 3.1, equations (3.1), (3.5) and (3.10), and Sections 4.1–4.4, including Theorem 4.50.
