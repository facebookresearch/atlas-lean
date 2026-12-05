# Equivalent Nullstellensatz conditions

Let $\mathcal C,\mathcal D$ be arbitrary categories and let
$L\dashv F\dashv G\dashv R$, where $L,G:\mathcal D\to\mathcal C$ and
$F,R:\mathcal C\to\mathcal D$. Assume $F$ is full and faithful; then $R$ is too.
Let $\theta:G\to L$ be the canonical points-to-pieces transformation.
For the triple $F\dashv G\dashv R$, let $\phi:F\to R$ be its canonical left-to-right
transformation.

The following conditions are equivalent:

1. Every $\theta_X$ is epic in $\mathcal C$.
2. For every $A\in\mathcal C$ and $X\in\mathcal D$, the map
   $\operatorname{Hom}_{\mathcal D}(X,FA)\to
   \operatorname{Hom}_{\mathcal C}(GX,GFA)$ induced by $G$ is injective.
3. Every $\phi_A$ is monic in $\mathcal D$.

The components are epic or monic in their respective categories; no pushouts or pullbacks are
assumed. These are componentwise conditions, not an assertion equating epimorphisms and
monomorphisms in functor categories without further hypotheses.

## Depends on

- [Canonical points-to-pieces transformation](points-to-pieces-transformation.md)
- [Canonical transformation between fully faithful outer adjoints](left-to-right-transformation.md)
- [Adjoint quadruple](../adjoint-quadruple.md)
- [Fully faithful functor](../../categories-and-functors/fully-faithful-functor.md)

## Proof depends on

## Sources

- P. T. Johnstone, *Remarks on punctual local connectedness*, Theory and Applications of
  Categories 25 (2011), 51–63, Lemma 2.3 and Corollary 2.2(ii).
  [Paper](https://tac.mta.ca/tac/volumes/25/3/25-03.pdf).
