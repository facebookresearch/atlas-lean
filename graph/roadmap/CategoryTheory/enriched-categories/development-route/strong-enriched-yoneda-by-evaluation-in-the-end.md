# Strong enriched Yoneda by evaluation in the end

Let $V$ be a complete and cocomplete symmetric monoidal closed category with unit $I$ and internal hom $[X,Y]_V$. Let $A$ be a small $V$-category, $a$ an object of $A$ and $F:A\to V$ a $V$-functor. Write $R_a=A(a,-)$ for the covariant representable and $[A,V]$ for the enriched functor category.

Evaluation at the identity $j_a:I\to A(a,a)$ gives an isomorphism in $V$,

$$
E(a,F)=[A,V](R_a,F)=\int_{x\in A}[A(a,x),F(x)]_V
\xrightarrow{\ \sim\ } F(a).
$$

The forward map projects the end at $a$ and evaluates the resulting internal hom on $j_a$. The inverse has components $F(a)\to[A(a,x),F(x)]_V$ adjoint to the action $A(a,x)\otimes F(a)\to F(x)$ of $F$.

This isomorphism is jointly $V$-natural in $(a,F)$ as a comparison of $V$-functors $A\otimes[A,V]\to V$. Both variables are covariant: the first acts on $E$ by precomposition with maps of representables and the second by postcomposition.

## Depends on

- [Covariant representables as an enriched functor of the opposite category](covariant-representables-as-an-enriched-functor-of-the-opposite-category.md)
- [Enriched categories and full functor mapping objects](enriched-functor-mapping.md)
- [Self-enrichment by internal homs: definition](../transport-and-change-of-base/self-enrichment-by-internal-homs/statement.md)
- [Monoidal closed category](../../monoidal-categories/closed-monoidal-categories/monoidal-closed-category.md)
- [E Hom tensor eq](../enriched-tensor-product/e-hom-tensor-eq.md): the hom object from $(a,F)$ to $(b,G)$ is $A(a,b)\otimes[A,V](F,G)$.

## Proof depends on

- [End Left](../weighted-coends-and-ends/mapping-end-orientation/end-left.md): the action on the target of an end component.
- [End Right](../weighted-coends-and-ends/mapping-end-orientation/end-right.md): the action on its source.
- [Representable uncurry](../enriched-natural-transformations-and-yoneda/graded-yoneda/representable-uncurry.md)
- [E Comp tensor eq](../enriched-tensor-product/e-comp-tensor-eq.md): composition in the tensor product of enriched categories.

## Related topics

- [Equiv](../enriched-natural-transformations-and-yoneda/graded-yoneda/equiv.md): the Yoneda bijection for unit-graded transformations.
- [Cotensor](../tensors-and-cotensors/scalar-cotensor/cotensor.md): pointwise cotensors of diagrams valued in the base.

## Sources

The isomorphism and its joint enriched naturality are derived here.

- G. M. Kelly, [*Basic Concepts of Enriched Category Theory*](https://tac.mta.ca/tac/reprints/articles/10/tr10.pdf), Cambridge University Press, 1982; published TAC reprint (2005), Section 2.4, equation (2.31), Section 3.1, equations (3.1), (3.5) and (3.10), and Sections 4.1–4.4, including Theorem 4.50 (not read; unverified).
