# Finite-variation comparison with ordinary vector-measure integration

Let E be real Banach, μ a vector measure with finite total variation, and \(f\in B_b(S;\mathbb R)\). Then bounded Bartle integration agrees with the ordinary vector-measure integral paired by real scalar multiplication:

$$I_\mu(f)=\int{}^{\!v} f\,d\mu.$$

The ordinary integral uses integrability against |μ|; bounded f is integrable here because |μ|(S)<∞.

## Proof outline

Finite total variation makes every bounded real integrand ordinarily integrable. The native indicator formula and real linearity identify finite-range integrals. Both ordinary and Bartle integrals preserve uniform limits, so the same simple approximants give the same limit. The finite-total-variation hypothesis is retained in this comparison.

## Depends on

- [Bounded Bartle integration through uniform simple approximation](../bounded-bartle-integration/bounded-bartle-integral.md)
- [Finite variation of a vector measure](../measure-variation/finite-variation.md)
- [Total variation of a Banach-valued measure](../measure-variation/total-variation.md)

## Proof depends on

- [Finite measurable representations give the same simple integral](../bounded-bartle-integration/simple-bartle-partition-formula.md)
- [Localized semivariation bound for bounded Bartle integration](../bounded-bartle-integration/bounded-bartle-semivariation-bound.md)
- [Uniform measurable simple-function approximation](../../../measurable-spaces/pointwise-bounded-measurable-functions-and-unifo/exists-simple-func-norm-sub-lt.md)
- [The totalized integral against a vector measure](../finite-variation-comparison/vector-measure-pairing-integral.md)
- [Vector pairing integration of a scalar indicator](../finite-variation-comparison/pairing-integral-indicator.md)
- [Finite variation makes bounded real integrands ordinarily integrable](../finite-variation-comparison/bounded-integrable-finite-variation.md)
- [Ordinary finite-variation integrals preserve uniform limits](../finite-variation-comparison/uniform-continuity-finite-variation-integral.md)

## Sources

- R. G. Bartle, N. Dunford and J. Schwartz, Weak Compactness and Vector Measures, Canadian Journal of Mathematics 7 (1955), 289–305. [Source edition](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0008414X00030406). Theorem 2.6(c),(f), pp. 295–296, with the specified finite-variation comparison.
- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842. [Source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/VectorMeasure/Integral.lean). VectorMeasure integral paired by scalar multiplication, with Integrable defined through total variation; this is a restricted comparison.
