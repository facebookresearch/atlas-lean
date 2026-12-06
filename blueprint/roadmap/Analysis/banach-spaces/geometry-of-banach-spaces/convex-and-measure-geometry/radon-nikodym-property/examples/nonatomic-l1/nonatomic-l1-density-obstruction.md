# The indicator-valued measure has no Bochner density

Let \(\lambda\) be Lebesgue measure on the probability interval \([0,1]\) and let \(K=\mathbb R\) or \(\mathbb C\). The map \(m(A)=\mathbf1_A\), as a class in \(L^1([0,1];K)\), is a norm-countably-additive vector measure with total variation \(\lvert m\rvert=\lambda\). It is absolutely continuous with respect to \(\lambda\) but has no Bochner density. In particular \(L^1([0,1];K)\) fails the Radon–Nikodym property.

## Proof outline

For disjoint sets the indicator remainder has \(L^1\) norm equal to the measure of their tail union. On any finite partition of \(A\) the sum of the norms of the indicators is \(\lambda(A)\), so \(\lvert m\rvert=\lambda\). If \(f\) were a density, apply the continuous functional \(h\mapsto\int_I h\,d\lambda\) for each dyadic interval \(I\). Scalar density uniqueness gives \(\int_I f(s)(t)\,d\lambda(t)=\mathbf1_I(s)\) off a common null set. For such \(s\) take the dyadic cells containing \(s\); their measures tend to zero, so their integrals of the fixed \(L^1\) element \(f(s)\) tend to zero, although the right-hand sides are all one. This computation is valid over both scalar fields.

## Depends on

- [The Radon–Nikodym property of a Banach space](../../characterizations/radon-nikodym-property.md)
- [The space $L^p$ of a measure](../../../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Bochner densities are unique almost everywhere](../../../../../../../MeasureTheory/signed-vector-measures/banach-valued-vector-measures/bochner-densities/bochner-density-uniqueness.md)
- [Continuous linear maps commute with density measures](../../../../../../../MeasureTheory/signed-vector-measures/banach-valued-vector-measures/bochner-densities/bochner-density-linear-map.md)
- [Variation is the least positive norm control](../../../../../../../MeasureTheory/signed-vector-measures/banach-valued-vector-measures/measure-variation/variation-minimal-control.md)
- [Integration on a measurable set is a bounded L1 functional](set-integral-l1-functional.md)
- [Bochner set integrals are uniformly small on sets of small measure](../../../../../../../MeasureTheory/signed-vector-measures/banach-valued-vector-measures/density-support/absolute-continuity-set-integrals.md)

## Sources

- E. Jiménez Fernández, E. A. Sánchez Pérez and D. Werner, [*Approximation of integration maps of vector measures and limit representations of Banach function spaces*](https://www.impan.pl/shop/en/publication/transaction/download/product/111297), Ann. Polon. Math. 120 (2017), §4, p. 75, and Example 4.4, p. 77: the Lebesgue indicator measure and its nondensity (its integration operator is the noncompact identity).
- G. P. Curbera and W. J. Ricker, [*On the Radon–Nikodým property in function spaces*](https://idus.us.es/server/api/core/bitstreams/2f8204d9-357c-47c0-92a1-c7b284c79bf4/content#page=2), Proc. Amer. Math. Soc. 145 (2017), Theorem 1, proof Steps 1–3, pp. 618–620, for the indicator construction and countable dyadic localization.
- G. Pisier, *Martingales in Banach Spaces (in connection with Type and Cotype)*, [9 February 2011 IHP notes](https://webusers.imj-prg.fr/~gilles.pisier/ihp-pisier.pdf), remark after Corollary 2.11, p. 42, for a separate martingale example of the failure of RNP in nonatomic \(L^1\).
