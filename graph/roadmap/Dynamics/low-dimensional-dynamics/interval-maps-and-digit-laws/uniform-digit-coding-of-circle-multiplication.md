# Uniform digit coding of circle multiplication

Let $m\ge2$ be an integer. On $X=\mathbb R/\mathbb Z$ let $T_m(x)=mx\bmod 1$ and let $\lambda$ be normalized length. Base-$m$ expansion gives an isomorphism modulo null sets between $(X,\lambda,T_m)$ and the one-sided left shift on $\{0,\ldots,m-1\}^{\mathbb N}$ with the product of the uniform digit laws. Each symbol has probability $1/m$.

Unfolding the base-$m$ notation, the map from sequences to the circle is

$$
(a_i)_{i\ge0}\longmapsto \sum_{i=0}^{\infty}\frac{a_i}{m^{i+1}}\bmod 1.
$$

## Depends on

- [Integer multiplication and digit cells on the circle](circle-multiplication-and-digit-cells.md)
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [One-sided left shift](../../ergodic-theory/mixing/shift.md)
- [Isomorphism modulo null sets](../../ergodic-theory/kolmogorov-sinai-entropy/is-isomorphic-mod0.md)

## Proof depends on

- [The shift preserves the product measure](../../ergodic-theory/mixing/measure-preserving-shift.md)
- [Mass of a product cylinder](../../ergodic-theory/kolmogorov-sinai-entropy/infinite-pi-cylinder-word.md)
- [Invariance of normalized length under integer multiplication](../../ergodic-theory/mixing/toral-endomorphisms/haar-correlations-and-inverse-fibres.md) in dimension one.

## Sources

- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=94), École normale supérieure course notes, 20 February 2010 version, E.9.40, p. 93 and solution p. 94, the measured conjugacy for $m\ge2$; E.2.5(1), pp. 15–16, for base two.
