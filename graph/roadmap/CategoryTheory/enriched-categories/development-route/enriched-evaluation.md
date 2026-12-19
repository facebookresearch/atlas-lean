# Enriched evaluation at an object

Let $V$ be symmetric monoidal closed. Assume its underlying category $V_0$ is
locally small and has all small limits. Let $A,B$ be $V$-categories such that the
mapping ends exist for every pair of $V$-functors $A\to B$. Fix an object $x$ of $A$.

Evaluation at $x$ is the $V$-functor

$$
E_x:[A,B]\longrightarrow B,\qquad F\longmapsto Fx
$$

whose map on the hom-object for $F,G$ is the end projection

$$
E_{x,FG}:[A,B]\,(F,G)\longrightarrow B(Fx,Gx).
$$

## Depends on

- [Enriched functor](enriched-functor.md)
- [Mapping object and its projections](mapping-object.md)
- [Enriched functor category](enriched-functor-category.md)

## Proof depends on

## Sources

- G. M. Kelly, [*Basic Concepts of Enriched Category Theory*](https://tac.mta.ca/tac/reprints/articles/10/tr10.pdf),
  Reprints in Theory and Applications of Categories 10 (2005), §2.2, (2.11),
  (2.14)–(2.15) and the paragraph between (2.16) and (2.17), p. 30.
