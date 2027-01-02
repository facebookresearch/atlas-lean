# Pointwise enriched Kan extensions

Let $V$ be a complete and cocomplete symmetric monoidal closed category.
Let $A$ and $B$ be small $V$-categories, $C$ a $V$-category, and
$K:A\to B$ and $F:A\to C$ enriched functors. Write $[B,C]$ and $[A,C]$
for the enriched functor categories and $K^*G=G\circ K$ for reindexing
along $K$. For $b\in B$, the weights $B(K-,b):A^{\mathrm{op}}\to V$ and
$B(b,K-):A\to V$ are restrictions of representables.

If the weighted colimits $B(K-,b)\star F$ exist for all $b\in B$, they
form a $V$-functor $L:B\to C$, the pointwise left Kan extension of $F$.
Its unit $F\to K^*L$ induces the isomorphism in $V$

$$
[B,C](L,G)\cong[A,C](F,K^*G).
$$

Independently, if the weighted limits $\{B(b,K-),F\}$ exist for all
$b\in B$, they form a $V$-functor $R:B\to C$, the pointwise right Kan
extension of $F$. Its counit $K^*R\to F$ induces the isomorphism in $V$

$$
[B,C](G,R)\cong[A,C](K^*G,F).
$$

Both comparisons are $V$-natural in $G:B\to C$ and in $F$ wherever the
respective extensions are chosen. With such choices for every $F$, the
left construction gives $\operatorname{Lan}_K\dashv K^*$ and the right
one gives $K^*\dashv\operatorname{Ran}_K$ as enriched adjunctions.

## Depends on

- [Enriched functor categories and precomposition](enriched-functor-mapping.md)
- [Enriched weighted colimits as coends](enriched-weighted-colimits.md)
- [Enriched weighted limits as ends](enriched-weighted-limits.md)

## Proof depends on

- [Strong enriched Yoneda by evaluation in the end](strong-enriched-yoneda-by-evaluation-in-the-end.md)

## Expansion

- The enriched actions of $B$ on the two families of restricted weights.
- Fubini's theorem for small enriched ends in $V$.
- The universal unit and counit of pointwise extension along $K$.
- Compatibility of the adjunctions with successive reindexing.

## Sources

- G. M. Kelly, [*Basic Concepts of Enriched Category Theory*](https://tac.mta.ca/tac/reprints/articles/10/tr10.pdf), Cambridge University Press, 1982; published TAC reprint (2005), Section 2.4, equation (2.31), Section 3.1, equations (3.1), (3.5) and (3.10), and Sections 4.1–4.4, including Theorem 4.50.
