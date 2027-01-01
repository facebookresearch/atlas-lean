# Precomposition and postcomposition on enriched mapping objects

Let $V$ be symmetric monoidal closed. Assume its underlying category $V_0$ is
locally small and has all small limits. Let $M:A'\to A$ and $N:B\to B'$ be
$V$-functors between $V$-categories. Suppose both enriched functor categories
$[A,B]$ and $[A',B']$ exist.

The $V$-functor

$$
[M,N]\colon[A,B]\longrightarrow[A',B']
$$

sends $F$ to $N\circ F\circ M$, written $NFM$. For any $F,G:A\to B$ its map

$$
[M,N]_{FG}:[A,B]\,(F,G)\longrightarrow[A',B']\,(NFM,NGM)
$$

is determined by the equations

$$
E'_{x,NFM,NGM}\circ[M,N]_{FG}
=N_{F(Mx),G(Mx)}\circ E_{Mx,FG}
$$

for all objects $x$ of $A'$. Here $E$ and $E'$ are the mapping end projections for
$[A,B]$ and $[A',B']$, respectively, and the subscript on $N$ denotes its map on the
indicated hom-object. These equations have domain $[A,B]\,(F,G)$ itself.

## Depends on

- [Enriched functor](enriched-functor.md)
- [Enriched functor category](enriched-functor-category.md)
- [Mapping object and its projections](mapping-object.md)

## Proof depends on

- [Universal property of the enriched end](enriched-end.md)
- [Joint enriched evaluation](joint-evaluation.md)

## Sources

- G. M. Kelly, [*Basic Concepts of Enriched Category Theory*](https://tac.mta.ca/tac/reprints/articles/10/tr10.pdf),
  Reprints in Theory and Applications of Categories 10 (2005), §2.3, p. 32, (2.26)
  and the paragraph introducing it.
