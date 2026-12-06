# Local geometric morphism

A geometric morphism $p:\mathcal E\to\mathcal S$ of elementary toposes is **local** if it is
connected and its direct image $p_*$ has a right adjoint, usually denoted $p^!$ or $p^\#$.
Thus a local geometric morphism has an adjoint string

$$
p^*\dashv p_*\dashv p^!
$$

with $p^*$ full and faithful. For connected $p$, such a right adjoint $p^!$ is automatically full
and faithful: in an adjoint triple whose first functor is full and faithful, so is the third.
Menni accordingly describes local morphisms as those whose direct image has a full and faithful
right adjoint.

Over a connected geometric morphism, existence of a right adjoint to $p_*$ implies preservation
of all $\mathcal S$-indexed colimits; the converse needs boundedness in the cited source. Local
connectedness is not part of being local.

## Depends on

- [Connected geometric morphism](connected-geometric-morphism.md)
- [Adjoint triple](../../../adjunctions-and-kan-extensions/adjoint-triple.md)
- [Fully faithful functor](../../../categories-and-functors/fully-faithful-functor.md)

## Proof depends on

## Sources

- P. T. Johnstone, *Remarks on punctual local connectedness*, Theory and Applications of
  Categories 25 (2011), 51–63, Corollary 3.3(v); §2, opening paragraph (p. 55) and the
  paragraph preceding Lemma 2.3 (p. 56). [Paper](https://tac.mta.ca/tac/volumes/25/3/25-03.pdf).
- F. W. Lawvere, *Axiomatic cohesion*, Theory and Applications of Categories 19 (2007),
  41–49, Definition 2(a) and its parenthetical remark (p. 43), citing P. T. Johnstone and
  I. Moerdijk, *Local maps of toposes*, Proc. London Math. Soc. 58 (1989), 281–305.
  [Paper](https://tac.mta.ca/tac/volumes/19/3/19-03.pdf).
- M. Menni, *Continuous cohesion over sets*, Theory and Applications of Categories 29
  (2014), 542–568, §3, for the full and faithful right adjoint.
  [Paper](https://tac.mta.ca/tac/volumes/29/20/29-20.pdf).
