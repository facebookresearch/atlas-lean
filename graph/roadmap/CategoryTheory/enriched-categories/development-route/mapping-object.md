# Mapping object between enriched functors

Let $V$ be symmetric monoidal closed. Assume its underlying category $V_0$ is
locally small and has all small limits. Let $A,B$ be $V$-categories and
$F,G:A\to B$ be $V$-functors. Consider the $V$-functor

$$
A^{\mathrm{op}}\otimes A\xrightarrow{F^{\mathrm{op}}\otimes G}
B^{\mathrm{op}}\otimes B\xrightarrow{\operatorname{Hom}_B}V,
\qquad (x,y)\longmapsto B(Fx,Gy).
$$

Whenever its enriched end exists, the **mapping object** from $F$ to $G$ and its
projections are denoted by

$$
[A,B]\,(F,G)=\int_{x\in A}B(Fx,Gx),\qquad
E_{x,FG}:[A,B]\,(F,G)\to B(Fx,Gx).
$$

This notation requires the end for this pair only, not the existence of ends for
all pairs of functors.

## Depends on

- [Enriched functor](enriched-functor.md)
- [Opposite of an enriched functor](../enriched-functors-and-functor-categories/enriched-opposite-functor/op.md)
- [Tensor product hom-objects](../enriched-tensor-product/e-hom-tensor-eq.md)
- [Enriched hom bifunctor](enriched-hom-bifunctor.md)
- [End of an enriched functor into the base](enriched-end.md)

## Proof depends on

## Sources

- G. M. Kelly, [*Basic Concepts of Enriched Category Theory*](https://tac.mta.ca/tac/reprints/articles/10/tr10.pdf),
  Reprints in Theory and Applications of Categories 10 (2005), §1.4, p. 12, after (1.18)
  and (1.19); §1.6, p. 15, after (1.29); §2.2, pp. 29–30, (2.10)–(2.11) and the
  discussion preceding (2.18).
