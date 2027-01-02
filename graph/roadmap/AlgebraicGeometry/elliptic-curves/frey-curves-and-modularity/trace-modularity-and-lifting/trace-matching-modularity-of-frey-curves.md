# Trace-matching modularity of Frey curves

For any Frey package, its rational Frey equation is modular in the trace-matching sense: some integral model after rational variable change and some positive level $N$ admit a weight-two cusp form with the specified coefficient conditions matching its $a_\ell$ at every good prime not dividing $N$.

## Depends on

- [Frey package](../frey-curves/frey-package.md)
- [Rational Frey curve](../frey-curves/frey-curve.md)
- [Integral model of a rational Weierstrass equation](../../reduction-and-integral-models/semistable-model/is-integral-model-of.md)
- [Modular model of level $N$](../../reduction-and-integral-models/modular-model-conductor/is-modular-model-of-level.md)
- [Trace matching and levels](trace-matching-modularity-and-levels.md)

## Proof depends on

- [Integral Frey curve](../frey-curves/frey-curve-int.md)
- [Comparison of the integral and rational Frey equations](normalized-fermat-solutions-and-frey-curves.md)
- [Semistability of the integral Frey curve](../frey-curves/frey-is-semistable-model.md)
- [Trace-matching modularity of semistable integral models](trace-matching-modularity-of-semistable-integral-models.md)

## Expansion

For the integral and rational Frey curves $W$ and $E$ of the same package, give public statements of the base-change identity $W_{\mathbb Q}=E$ and the nonvanishing of $\Delta(W)$ (the private lemmas `FreyPackage.freyCurveInt_map` and `FreyPackage.freyCurveInt_Δ_ne_zero` in `library/MathlibExt/AlgebraicGeometry/EllipticCurve/FreyCurve.lean`). The remaining inputs are the trace-matching predicate for rational equations and the modularity theorem for semistable integral models of nonzero discriminant.

## Conventions

For the input carrier and the integral-to-rational comparison, see [Frey packages and their models](normalized-fermat-solutions-and-frey-curves.md).

## Sources

- Anthropic, [FreyPackage.frey_isModular](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_FreyPackage_frey_isModular.lean#L131).
- Anthropic, [the proof route](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/PROOF-PATH.md).
