# Direct-image preservation and existence of a further right adjoint

Let $p:\mathcal E\to\mathcal S$ be a connected geometric morphism of elementary toposes.
Consider:

1. $p_*$ preserves epimorphisms;
2. $p_*$ preserves coequalizers of equivalence relations;
3. $p_*$ preserves all coequalizers;
4. $p_*$ preserves all $\mathcal S$-indexed colimits;
5. $p_*$ has a right adjoint, so $p$ is local.

Then $(5)\Rightarrow(4)\Leftrightarrow(3)\Rightarrow(2)\Leftrightarrow(1)$.
If $\mathcal S$ has a natural number object, $(2)\Rightarrow(3)$ also holds.
If $p$ is bounded, $(4)\Rightarrow(5)$ also holds.

The extra hypotheses belong to the displayed implications; none is silently imposed on the
whole five-condition comparison. Indexed colimits include finite colimits in each fibre and
coproducts indexed by objects of $\mathcal S$. Boundedness is in the sense of Johnstone's
*Sketches of an Elephant*, Definition B3.1.7, whose terminology the cited paper adopts. A
natural number object of $\mathcal S$ is an object $N$ with $0:1\to N$ and $s:N\to N$ such that
every $x:1\to X$ and $f:X\to X$ determine a unique $h:N\to X$ with $h0=x$ and $hs=fh$.

## Depends on

- [Connected geometric morphism](../../geometric-morphisms/connectedness-properties-of-geometric-morphisms/connected-geometric-morphism.md)
- [Local geometric morphism](../../geometric-morphisms/connectedness-properties-of-geometric-morphisms/local-geometric-morphism.md)

## Proof depends on

- [Connectedness and indexed coproducts](connectedness-and-indexed-coproducts.md)

## Sources

- P. T. Johnstone, *Remarks on punctual local connectedness*, Theory and Applications of
  Categories 25 (2011), 51–63, Corollary 3.3 and its proof.
  [Paper](https://tac.mta.ca/tac/volumes/25/3/25-03.pdf).
- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic*, Springer, 1992, §VI.1,
  for natural number objects.
