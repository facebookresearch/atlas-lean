# Site characterisation of punctual local connectedness

Let $p:\mathcal E\to\mathbf{Set}$ be a bounded geometric morphism. Then $p$ is punctually
locally connected if and only if $\mathcal E$ has a small site of definition
$(\mathcal C,J)$ satisfying:

1. $\mathcal C$ has a terminal object $1$;
2. each covering sieve on $U$ is connected as a full subcategory of $\mathcal C/U$;
3. every object $U$ has a point, that is a morphism $1\to U$ in $\mathcal C$.

Connectedness of the covering sieves includes nonemptiness. The site need not be
subcanonical or closed under finite products. Boundedness is as in *Sketches of an
Elephant*, Definition B3.1.7, the terminology adopted by the source.

In a site satisfying these conditions, every nonzero sheaf has a global point: if
$F(U)$ contains an element, restricting along a point $1\to U$ yields an element of
$F(1)$. This proves the points-to-pieces epimorphism condition over Set; it is not an
assertion about global points over an arbitrary relative base.

## Depends on

- [Locally connected sites](locally-connected-site.md)
- [Geometric morphism](../connectedness-properties-of-geometric-morphisms/geometric-morphism.md)
- [Punctually locally connected geometric morphism](../../cohesion/punctual-local-connectedness/punctually-locally-connected-geometric-morphism.md)

## Proof depends on

- [Site characterisations of local connectedness](locally-connected-iff-site.md)

## Sources

- P. T. Johnstone, *Remarks on punctual local connectedness*, Theory and Applications of
  Categories 25 (2011), 51–63, Proposition 1.4 and its proof.
  [Paper](https://tac.mta.ca/tac/volumes/25/3/25-03.pdf).
