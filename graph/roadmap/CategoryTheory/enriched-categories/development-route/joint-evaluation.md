# Joint enriched evaluation

Let $V$ be symmetric monoidal closed. Assume its underlying category $V_0$ is
locally small and has all small limits. Let $A,B$ be $V$-categories such that the
mapping ends exist for all pairs of $V$-functors $A\to B$. **Joint evaluation** is
the $V$-functor

$$
E:[A,B]\otimes A\longrightarrow B
$$

with the following partial functors:

$$
E(-,x)=E_x:[A,B]\to B,\qquad E(F,-)=F:A\to B
$$

for each object $x$ of $A$ and $V$-functor $F:A\to B$. Here $E_x$ is enriched
evaluation at $x$. The domain uses the tensor product of $V$-categories.

## Depends on

- [Enriched functor category](enriched-functor-category.md)
- [Enriched evaluation at an object](enriched-evaluation.md)
- [Tensor product hom-objects](../enriched-tensor-product/e-hom-tensor-eq.md)

## Proof depends on

- [Compatibility of partial enriched functors](partial-functors.md)
- [Naturality of the end projections](enriched-end.md)
- [Enriched hom bifunctor](enriched-hom-bifunctor.md)

## Sources

- G. M. Kelly, [*Basic Concepts of Enriched Category Theory*](https://tac.mta.ca/tac/reprints/articles/10/tr10.pdf),
  Reprints in Theory and Applications of Categories 10 (2005), §2.2, p. 30, (2.17)
  and its verification using (1.21), (1.29), (1.40) and §1.8(c).
