# Bounded PLC morphisms are locally connected, hyperconnected and local

Let $p:\mathcal E\to\mathcal S$ be a bounded geometric morphism of elementary toposes, and
suppose $\mathcal S$ has a natural number object. Then $p$ is punctually locally connected if
and only if $p$ is:

1. locally connected;
2. hyperconnected; and
3. local.

The forward direction uses the connected and locally connected hypotheses included in the
definition of PLC. Boundedness is in the sense of Johnstone's *Sketches of an Elephant*,
Definition B3.1.7, whose terminology the cited paper adopts. A natural number object of
$\mathcal S$ is an object $N$ with $0:1\to N$ and $s:N\to N$ such that every $x:1\to X$ and
$f:X\to X$ determine a unique $h:N\to X$ with $h0=x$ and $hs=fh$. These are the hypotheses of
the cited theorem; no two of the three conditions imply the third in general.

## Depends on

- [Punctually locally connected geometric morphism](punctually-locally-connected-geometric-morphism.md)
- [Essential and locally connected geometric morphisms](../../geometric-morphisms/connectedness-properties-of-geometric-morphisms/essential-and-locally-connected-geometric-morphisms.md)
- [Hyperconnected geometric morphism](../../geometric-morphisms/connectedness-properties-of-geometric-morphisms/hyperconnected-geometric-morphism.md)
- [Local geometric morphism](../../geometric-morphisms/connectedness-properties-of-geometric-morphisms/local-geometric-morphism.md)

## Proof depends on

- [PLC is equivalent to hyperconnectedness and preservation of epimorphisms](plc-iff-hyperconnected-and-direct-image-preserves-epis.md)
- [Direct-image preservation and existence of a further right adjoint](direct-image-preservation-and-localness.md)

## Sources

- P. T. Johnstone, *Remarks on punctual local connectedness*, Theory and Applications of
  Categories 25 (2011), 51–63, Theorem 3.4 and the paragraph following it (p. 61), using
  Lemma 3.1(ii) and Corollary 3.3. [Paper](https://tac.mta.ca/tac/volumes/25/3/25-03.pdf).
- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic*, Springer, 1992, §VI.1,
  for natural number objects.
