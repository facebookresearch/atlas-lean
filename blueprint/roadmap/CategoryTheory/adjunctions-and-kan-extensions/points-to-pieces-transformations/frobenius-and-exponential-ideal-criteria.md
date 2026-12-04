# Frobenius reciprocity and exponential-ideal criteria

Let $\mathcal C,\mathcal D$ be cartesian closed categories and let
$F:\mathcal C\to\mathcal D$ have a left adjoint $L$ with counit $\beta:LF\to1_{\mathcal C}$.

1. $F$ preserves exponentials by its canonical comparison
   $F(B^A)\to(FB)^{FA}$ if and only if, for every $Z\in\mathcal D$ and $A\in\mathcal C$,
   the Frobenius morphism

   $$
   \langle L\pi_1,\ \beta_A\circ L\pi_2\rangle:
   L(Z\times FA)\longrightarrow LZ\times A
   $$

   is an isomorphism.
2. If $F$ is full and faithful, $L$ preserves binary products if and only if the replete image
   of $F$ is an exponential ideal in $\mathcal D$: whenever $B\cong FA$, every
   $B^Z$ lies in that image for $Z\in\mathcal D$. More precisely, this holds if and only if
   the canonical map $F(A^{LZ})\to(FA)^Z$ is an isomorphism for every $A,Z$.

The exponential comparison in (1) is the transpose of
$F(B^A)\times FA\cong F(B^A\times A)\xrightarrow{F\mathrm{ev}}FB$; the product isomorphism
exists because $F$ is a right adjoint. The comparison in (2) is the transpose across $L\dashv F$
and cartesian closure of the product comparison followed by the counit and evaluation.
No extensivity, topos or boundedness hypothesis is used.

## Depends on

- [Adjunction](../adjunction.md)
- [Monoidal closed category](../../monoidal-categories/monoidal-closed-category.md)
- [Fully faithful functor](../../categories-and-functors/fully-faithful-functor.md)

## Proof depends on

## Sources

- P. T. Johnstone, *Remarks on punctual local connectedness*, Theory and Applications of
  Categories 25 (2011), 51–63, Lemma 2.6(i)–(ii), citing *Sketches of an Elephant*, A1.5.8
  and A4.3.1. [Paper](https://tac.mta.ca/tac/volumes/25/3/25-03.pdf).
