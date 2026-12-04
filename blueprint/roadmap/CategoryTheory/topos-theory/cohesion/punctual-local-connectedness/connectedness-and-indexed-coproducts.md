# Connectedness is equivalent to preservation of indexed coproducts by direct image

Let $p:\mathcal E\to\mathcal S$ be a geometric morphism of elementary toposes. Then $p$ is
connected if and only if its direct image $p_*$ preserves $\mathcal S$-indexed coproducts.
Indexed coproducts are the dependent sums over objects of the base $\mathcal S$, not only
coproducts indexed by external sets.

Consequently, if $p$ is connected, $p_*$ preserves finite coproducts. If $\mathcal S$ has a
natural number object, it also preserves the natural number object: inverse image preserves it
and the unit $1_{\mathcal S}\to p_*p^*$ is an isomorphism. A natural number object is an object
$N$ with $0:1\to N$ and $s:N\to N$ such that every $x:1\to X$ and $f:X\to X$ determine a unique
$h:N\to X$ with $h0=x$ and $hs=fh$.

## Depends on

- [Connected geometric morphism](../../geometric-morphisms/connectedness-properties-of-geometric-morphisms/connected-geometric-morphism.md)

## Proof depends on

## Sources

- P. T. Johnstone, *Remarks on punctual local connectedness*, Theory and Applications of
  Categories 25 (2011), 51–63, Proposition 3.2 and the paragraphs following it, citing
  *Sketches of an Elephant*, C3.4.14. [Paper](https://tac.mta.ca/tac/volumes/25/3/25-03.pdf).
- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic*, Springer, 1992, §VI.1,
  for natural number objects and their preservation by inverse images.
