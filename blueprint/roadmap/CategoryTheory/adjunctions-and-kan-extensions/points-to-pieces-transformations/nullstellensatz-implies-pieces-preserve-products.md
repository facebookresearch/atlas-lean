# The Nullstellensatz makes the pieces functor preserve binary products

Let $\mathcal C$ and $\mathcal D$ be cartesian closed categories and suppose
$L\dashv F\dashv G\dashv R$, with $L,G:\mathcal D\to\mathcal C$, $F,R:\mathcal C\to\mathcal D$
and $F$ full and faithful. Assume:

- the equivalent Nullstellensatz conditions hold;
- $F$ preserves exponentials: the canonical comparison $F(B^A)\to(FB)^{FA}$, the transpose of
  $F(B^A)\times FA\cong F(B^A\times A)\xrightarrow{F\mathrm{ev}}FB$, is an isomorphism for all
  $A,B$;
- every monomorphism in $\mathcal D$ is strong: it has the right lifting property against every
  epimorphism.

Then the canonical comparison

$$
L(X\times Y)\longrightarrow LX\times LY
$$

is an isomorphism for every $X,Y\in\mathcal D$: $L$ preserves binary products.
The conclusion is binary-product preservation; preservation of the terminal object is not
asserted without an additional hypothesis. No topos, extensivity or boundedness assumption is
needed.

## Depends on

- [Equivalent Nullstellensatz conditions](nullstellensatz-conditions.md)
- [Adjoint quadruple](../adjoint-quadruple.md)
- [Fully faithful functor](../../categories-and-functors/fully-faithful-functor.md)
- [Monoidal closed category](../../monoidal-categories/monoidal-closed-category.md)
- [Cartesian closed functor](../../monoidal-categories/cartesian-closed-functors/cartesian-closed-functor.md)

## Proof depends on

- [Epicity of the canonical transformation and the reflection unit](epic-canonical-map-and-unit.md)
- [An invertible exponential comparison makes the Frobenius morphism invertible](../../monoidal-categories/cartesian-closed-functors/frobenius-isomorphism-from-exponential-comparison.md)
- [The reflector of an exponential ideal preserves binary products](../../monoidal-categories/exponential-ideals/reflector-preserves-binary-products.md)
- [Exponential ideal](../../monoidal-categories/exponential-ideals/exponential-ideal.md)
- [Exponential comparison with a fully faithful right adjoint](frobenius-and-exponential-ideal-criteria.md)
- [Epimorphic reflection units and strong subobjects](epimorphic-reflection-and-strong-subobjects.md)

## Sources

- P. T. Johnstone, *Remarks on punctual local connectedness*, Theory and Applications of
  Categories 25 (2011), 51–63, Proposition 2.7, using Lemmas 2.4(ii) and 2.6(ii).
  [Paper](https://tac.mta.ca/tac/volumes/25/3/25-03.pdf).
