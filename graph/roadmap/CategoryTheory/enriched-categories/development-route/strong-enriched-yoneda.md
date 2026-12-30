# The strong enriched Yoneda lemma

Let $V$ be a complete and cocomplete symmetric monoidal closed category with
unit $I$ and internal hom $[X,Y]_V$. Let $A$ be a small $V$-category,
$a$ an object of $A$ and $F:A\to V$ a $V$-functor. Evaluation at the
identity $I\to A(a,a)$ gives an isomorphism in $V$,

$$
[A,V](A(a,-),F)
=\int_{x\in A}[A(a,x),F(x)]_V
\;\cong\; F(a),
$$

$V$-natural in both $a$ and $F$. Here $[A,V]$ is the enriched functor
category. The inverse has components $F(a)\to[A(a,x),F(x)]_V$ adjoint
to the action $A(a,x)\otimes F(a)\to F(x)$ of $F$.

## Depends on

- [Enriched functor categories and their hom objects](enriched-functor-mapping.md)
- [Self-enrichment by internal homs](../transport-and-change-of-base/self-enrichment-by-internal-homs/statement.md)
- [Covariant enriched representables](../enriched-natural-transformations-and-yoneda/representable/covariant-representable.md)

## Proof depends on

- [Pointwise cotensors of diagrams valued in the base](../tensors-and-cotensors/scalar-cotensor/cotensor.md)
- [The Yoneda bijection for unit-graded transformations](../enriched-natural-transformations-and-yoneda/graded-yoneda/equiv.md)

## Expansion

- The enriched functor $A^{\mathrm{op}}\to[A,V]$ of covariant representables.
- The hom-object evaluation isomorphism and its joint enriched naturality.

## Sources

- G. M. Kelly, [*Basic Concepts of Enriched Category Theory*](https://tac.mta.ca/tac/reprints/articles/10/tr10.pdf), Cambridge University Press, 1982; published TAC reprint (2005), Section 2.4, equation (2.31), Section 3.1, equations (3.1), (3.5) and (3.10), and Sections 4.1–4.4, including Theorem 4.50.
