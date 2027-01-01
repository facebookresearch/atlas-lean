# Strict dominance of the real Lotka root for a density

Let $\varphi\ge 0$ be a measurable net maternity density on $[0,\infty)$, not almost everywhere zero, with all exponential moments finite. For $z\in\mathbb C$ put

$$
F(z)=\int_0^\infty e^{-za}\varphi(a)\,da.
$$

If $r\in\mathbb R$ satisfies $F(r)=1$, then every nonreal solution $z$ of $F(z)=1$ satisfies $\operatorname{Re}z<r$. No upper bound on reproductive age is assumed.

## Depends on

- [Exponential integrability of net maternity](net-maternity-exponential-moments.md)
- [Lotka transform at a complex argument](../../matrix-population-models/char-fun-complex.md)

## Proof depends on

- [Shape of the Lotka transform without an age cutoff](lotka-transform-on-the-real-line.md)
- [Modulus of the complex exponential](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md)
- [Norm of an integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [A probability density defines a probability measure](../../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/monte-carlo-and-importance-sampling/is-probability-measure-with-density-of-r.md)
- [Real integrals against a law with a density](../../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/monte-carlo-and-importance-sampling/integral-with-density-of-real.md)
- [Addition law for the complex exponential](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/addition-law-for-the-complex-exponential.md)
- [Characteristic function of a measure](../../../../../Probability/characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/char-fun.md)
- [A characteristic function equal to one detects lattice support](../../../../../Probability/characteristic-functions/lattice-distributions/char-fun-eq-one-iff-measure-eq-one-of-la.md)
- [Lebesgue measure of a closed interval](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/closed-interval.md)
- [Countable sets have Lebesgue measure zero](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/countable-null.md)

## Expansion

Separate the bound $\operatorname{Re}z\le r$ from the exclusion of nonreal roots on the line $\operatorname{Re}z=r$.

## Related topics

- [Failure of strict dominance for periodic fertility in discrete time](periodic-fertility-and-lotka-roots.md)

## Sources

- ATLAS, `library/Domains/Biology/Ecology/LotkaCharacteristicEquation.lean`, `charFunComplex`, for the complex transform (conventions only).
- ATLAS, `library/Domains/Biology/Ecology/LotkaCharacteristicRoot.lean`, `IsNetMaternity.integrable_exp`, for the moment condition (conventions only). Strict dominance without a last reproductive age is derived here.
