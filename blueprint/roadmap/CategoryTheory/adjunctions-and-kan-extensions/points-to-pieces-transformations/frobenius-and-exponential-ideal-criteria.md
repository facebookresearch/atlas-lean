# Exponential comparison with a fully faithful right adjoint

Let $\mathcal C,\mathcal D$ be cartesian closed categories. Let
$F:\mathcal C\to\mathcal D$ be full and faithful, with left adjoint $L$ and counit
$\epsilon:LF\to1_{\mathcal C}$. For $A\in\mathcal C$ and $Z\in\mathcal D$, let

$$
\mu_{A,Z}:F(A^{LZ})\longrightarrow(FA)^Z
$$

be the comparison corresponding, under the adjunction and cartesian closure, to

$$
L(F(A^{LZ})\times Z)\longrightarrow LF(A^{LZ})\times LZ
\xrightarrow{\epsilon_{A^{LZ}}\times1}A^{LZ}\times LZ
\xrightarrow{\mathrm{ev}}A.
$$

Then $L$ preserves binary products if and only if every canonical comparison
$\mu_{A,Z}$ is an isomorphism. This is the comparison-map form of the criterion, not
merely an assertion that some exponential object lies in the essential image.
No extensivity, topos or boundedness assumption is imposed.

## Depends on

- [Adjunction](../adjunction.md)
- [Monoidal closed category](../../monoidal-categories/monoidal-closed-category.md)
- [Fully faithful functor](../../categories-and-functors/fully-faithful-functor.md)

## Proof depends on

- [Yoneda lemma](../../categories-and-functors/yoneda-lemma.md)

## Sources

- P. T. Johnstone, *Remarks on punctual local connectedness*, TAC 25 (2011), 51–63,
  the final comparison-map form of Lemma 2.6(ii), citing *Sketches of an Elephant*,
  A4.3.1. [Paper](https://tac.mta.ca/tac/volumes/25/3/25-03.pdf).
