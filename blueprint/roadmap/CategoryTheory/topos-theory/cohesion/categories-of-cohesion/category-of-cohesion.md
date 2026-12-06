# Category of cohesion

Let $\mathcal E$ and $\mathcal S$ be extensive cartesian closed categories. A
**category of cohesion** structure on $\mathcal E$ relative to $\mathcal S$ consists of an
adjoint string of four functors

$$
p_!\dashv p^*\dashv p_*\dashv p^!,\qquad
p_!,p_*:\mathcal E\to\mathcal S,\quad p^*,p^!:\mathcal S\to\mathcal E,
$$

satisfying:

1. $p_!$ preserves finite products, and $p^!$ is full and faithful;
2. for all $X\in\mathcal E$ and $W\in\mathcal S$, the canonical comparison is a natural
   isomorphism $p_!(X^{p^*W})\cong p_!(X)^W$;
3. the Nullstellensatz: the canonical map $p_*\to p_!$ is epic in $\mathcal S$.

Lawvere states that, equivalently, the canonical map $p^*\to p^!$ is monic in $\mathcal E$.
The extensive categories are finitary extensive; finite products include the terminal object.
Menni reformulates this definition as a pre-cohesive category satisfying the continuity
condition (2).

## Depends on

- [Finitary extensive category](../../../regular-and-extensive-categories/finitary-extensive-category.md)
- [Monoidal closed category](../../../monoidal-categories/monoidal-closed-category.md)
- [Adjoint quadruple](../../../adjunctions-and-kan-extensions/adjoint-quadruple.md)
- [Fully faithful functor](../../../categories-and-functors/fully-faithful-functor.md)
- [Canonical points-to-pieces transformation](../../../adjunctions-and-kan-extensions/points-to-pieces-transformations/points-to-pieces-transformation.md)
- [Equivalent Nullstellensatz conditions](../../../adjunctions-and-kan-extensions/points-to-pieces-transformations/nullstellensatz-conditions.md)
- [Pre-cohesive category](pre-cohesive-category.md)

## Proof depends on

## Sources

- F. W. Lawvere, *Axiomatic cohesion*, Theory and Applications of Categories 19 (2007),
  41–49, Definition 2(a)–(c) and the following remark (pp. 43–44).
  [Paper](https://tac.mta.ca/tac/volumes/19/3/19-03.pdf).
- P. T. Johnstone, *Remarks on punctual local connectedness*, Theory and Applications of
  Categories 25 (2011), 51–63, Lemma 2.3, for the equivalence of the two Nullstellensatz forms.
  [Paper](https://tac.mta.ca/tac/volumes/25/3/25-03.pdf).
- M. Menni, *Continuous cohesion over sets*, Theory and Applications of Categories 29
  (2014), 542–568, Definition 2.6. [Paper](https://tac.mta.ca/tac/volumes/29/20/29-20.pdf).
