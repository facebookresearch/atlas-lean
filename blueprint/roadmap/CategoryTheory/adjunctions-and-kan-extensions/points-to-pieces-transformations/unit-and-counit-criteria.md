# Unit and counit criteria for the canonical transformations

Let $\mathcal C,\mathcal D$ be arbitrary categories.

1. Let $F\dashv G\dashv R$, with $F$ and $R$ full and faithful, and let
   $\phi:F\to R$ be the canonical transformation of the triple,
   $\phi=\epsilon R\circ(F\delta)^{-1}:F\cong FGR\to R$, where $\epsilon$ is the counit of
   $F\dashv G$ and $\delta$ the invertible counit of $G\dashv R$. Then every component of $\phi$
   is monic if and only if every component of $\epsilon$ is monic.
2. Let $L\dashv F\dashv G$, with $F$ full and faithful, and let $\theta:G\to L$ be the
   canonical transformation. If every component of $\theta$ is epic, then every component of
   the unit of $L\dashv F$ is epic. The converse holds when $G$ preserves epimorphisms, for
   instance when $G$ has a right adjoint.

Monic and epic are componentwise, in the codomain categories of the transformations. No
pullbacks, pushouts or factorization system are assumed.

## Depends on

- [The canonical transformation of an adjoint triple with fully faithful middle functor](points-to-pieces-transformation.md)
- [Adjoint triple](../adjoint-triple.md)
- [Fully faithful functor](../../categories-and-functors/fully-faithful-functor.md)

## Proof depends on

## Sources

- P. T. Johnstone, *Remarks on punctual local connectedness*, Theory and Applications of
  Categories 25 (2011), 51–63, Corollary 2.2(ii) and Lemma 2.4(i)–(ii).
  [Paper](https://tac.mta.ca/tac/volumes/25/3/25-03.pdf).
