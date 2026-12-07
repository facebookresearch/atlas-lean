# The canonical transformation is epic iff the unit is epic and epimorphisms are preserved

Let $L\dashv F\dashv G$, with $F:\mathcal C\to\mathcal D$ full and faithful and
$L,G:\mathcal D\to\mathcal C$. Suppose that $\mathcal D$ has pullbacks and that
epimorphisms in $\mathcal D$ are stable under pullback.

Then every component of the canonical transformation $\theta:G\to L$ is epic if and only if:

1. every component of the unit of $L\dashv F$ is epic; and
2. $G$ preserves epimorphisms.

The pullback and stability hypotheses are on $\mathcal D$, the domain of $G$; every elementary
topos satisfies them.

## Depends on

- [The canonical transformation of an adjoint triple with fully faithful middle functor](points-to-pieces-transformation.md)
- [Adjoint triple](../adjoint-triple.md)
- [Fully faithful functor](../../categories-and-functors/fully-faithful-functor.md)

## Proof depends on

- [Epicity of the canonical transformation and the reflection unit](epic-canonical-map-and-unit.md)

## Sources

- P. T. Johnstone, *Remarks on punctual local connectedness*, Theory and Applications of
  Categories 25 (2011), 51–63, Corollary 2.5 and its proof.
  [Paper](https://tac.mta.ca/tac/volumes/25/3/25-03.pdf).
