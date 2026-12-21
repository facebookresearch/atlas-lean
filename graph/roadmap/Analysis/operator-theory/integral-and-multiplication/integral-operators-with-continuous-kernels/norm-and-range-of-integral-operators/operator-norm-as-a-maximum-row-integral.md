# Operator norm as the maximum absolute row integral

Let $k:[0,1]^2\to\mathbb R$ be continuous. On real $C([0,1])$ with its supremum norm, let $K$ act by $(Kf)(x)=\int_0^1 k(x,y)f(y)\,dy$. Its operator norm is

$$
 \|K\|=\max_{0\le x\le 1}\int_0^1 |k(x,y)|\,dy.
$$

## Depends on

- [Continuous functions on the unit interval](../kernel-space.md)
- [Continuous kernels on the unit square](../kernel-type.md)
- [Integral operator with a continuous kernel](../kernel-operator.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Evaluation formula for the integral operator](../kernel-operator-apply.md): evaluation at a fixed output point gives integration against one row.
- [Norm of an integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): bounding $|f|$ by one gives the absolute row integral as an upper bound at each output point.
- [Extreme value theorem](../../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): uniform continuity of $k$ on the square makes $x\mapsto\int_0^1|k(x,y)|\,dy$ continuous, so it attains its maximum on $[0,1]$.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../../Topology/metric-spaces/heine-borel.md)
- [Continuity on a compact uniform space implies uniform continuity](../../../../../Topology/uniform-spaces/the-heine-cantor-theorem/continuity-on-a-compact-uniform-space-implies-un.md)
- [Continuous maps are Borel measurable](../../../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md)
- [Lebesgue measure of a half-open interval](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure-of-a-half-open-interval.md)
- [Integrability of bounded measurable functions for finite measures](../../../../../Probability/correlation-inequalities/harris-fkg-bk/continuous-fkg/integrable-of-bdd.md)
- [Monotonicity of the integral of integrable functions](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md)
- [Additivity of the integral of integrable functions](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Integral of a constant](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md)

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, §5.2, Example 5.17, p. 99](https://www.math.ucdavis.edu/~hunter/book/ch5.pdf#page=10), states the norm equality. Its proof is posed as an exercise in [Exercise 5.5, p. 121](https://www.math.ucdavis.edu/~hunter/book/ch5.pdf#page=32). The operator norm and its supremum characterizations are (5.2)–(5.3), p. 95; their equivalence is posed as an exercise in Exercise 5.1, p. 120.

## Related topics

- [Norm bound for a kernel integral operator](../norm-kernel-operator-le.md): the supremum of the kernel bounds the norm but need not equal it.
