# Enriched functor category

Let $V$ be symmetric monoidal closed. Assume its underlying category $V_0$ is
locally small and has all small limits. Let $A,B$ be $V$-categories. Suppose the
[mapping object](mapping-object.md) $[A,B]\,(F,G)$ exists for every pair of
$V$-functors $F,G:A\to B$. Write $E_{x,FG}$ for its projection to $B(Fx,Gx)$.

The **functor category** $[A,B]$ is the $V$-category with these functors as objects
and these mapping objects as hom-objects. For every triple $F,G,H$, its composition
map, with factors in order of application,

$$
m:[A,B]\,(F,G)\otimes[A,B]\,(G,H)\longrightarrow[A,B]\,(F,H)
$$

is uniquely specified by the equations, one for each object $x$ of $A$,

$$
E_{x,FH}\circ m=m^B_{Fx,Gx,Hx}\circ(E_{x,FG}\otimes E_{x,GH}),
$$

where $m^B$ is composition in $B$. For each $F$, the identity $j_F:I\to[A,B]\,(F,F)$
from the tensor unit $I$ is uniquely specified by

$$
E_{x,FF}\circ j_F=j^B_{Fx}
$$

for every $x$, where $j^B_{Fx}$ is the identity at $Fx$ in $B$.

## Depends on

- [Enriched category](../categories-enriched-in-a-monoidal-category/statement.md)
- [Enriched functor](enriched-functor.md)
- [Mapping object between enriched functors](mapping-object.md)

## Proof depends on

- [Universal property of the enriched end](enriched-end.md)

## Sources

- G. M. Kelly, [*Basic Concepts of Enriched Category Theory*](https://tac.mta.ca/tac/reprints/articles/10/tr10.pdf),
  Reprints in Theory and Applications of Categories 10 (2005), §2.2, pp. 29–30,
  after (2.13) through (2.15), with the tensor factors of (2.14) written in reverse
  order here; see also §1.7, (1.43), and §1.8(g)–(h).
