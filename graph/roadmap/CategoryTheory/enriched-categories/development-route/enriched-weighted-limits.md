# Enriched weighted limits as ends

Let $V$ be a complete and cocomplete symmetric monoidal closed category,
$A$ a small $V$-category and $C$ a $V$-category. For $V$-functors
$W:A\to V$ and $F:A\to C$, a limit of $F$ with weight $W$ is an object
$\{W,F\}$ of $C$ with an isomorphism in $V$,

$$
C(c,\{W,F\})\cong [A,V](W,C(c,F-)),
$$

$V$-natural in $c\in C$. The right side is a hom object of the enriched
functor category. For choices of these limits the comparison is also
$V$-natural contravariantly in $W$ and covariantly in $F$.

Suppose $C$ has cotensors $[v,y]_C$, characterized by the $V$-natural
isomorphism $C(c,[v,y]_C)\cong[v,C(c,y)]_V$ for $v\in V$ and $c,y\in C$,
where $[-,-]_V$ is the internal hom. If the enriched end of the bifunctor
$(a,b)\mapsto[W(a),F(b)]_C$ exists, it gives this limit:

$$
\{W,F\}\cong\int_{a\in A}[W(a),F(a)]_C.
$$

Here an enriched end has a wedge that each $C(c,-)$ sends to an end in $V$.

## Depends on

- [Enriched functor categories and their hom objects](enriched-functor-mapping.md)
- [Self-enrichment by internal homs](../transport-and-change-of-base/self-enrichment-by-internal-homs/statement.md)
- [Covariant enriched representables](../enriched-natural-transformations-and-yoneda/representable/covariant-representable.md)

## Proof depends on

None beyond the stated universal properties.

## Expansion

- Cotensors in an arbitrary $V$-category and their two variances.
- Enriched ends and their universal wedges in $C$.
- The weighted-limit functor on pairs of weights and diagrams admitting limits.

## Sources

- G. M. Kelly, [*Basic Concepts of Enriched Category Theory*](https://tac.mta.ca/tac/reprints/articles/10/tr10.pdf), Cambridge University Press, 1982; published TAC reprint (2005), Section 2.4, equation (2.31), Section 3.1, equations (3.1), (3.5) and (3.10), and Sections 4.1–4.4, including Theorem 4.50.
