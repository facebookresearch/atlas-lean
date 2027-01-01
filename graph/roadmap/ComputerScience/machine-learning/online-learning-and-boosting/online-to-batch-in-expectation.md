# Online-to-batch conversion in expectation

Let $d$ be a natural number and $K\subseteq\mathbb R^d$ a nonempty convex set. Run the i.i.d. online protocol
for $T\ge 1$ rounds, with decisions $w_t\in K$, examples $z_t$ of law $D$ and loss $\ell$.
Let $L_D(w)=\mathbb E_{z\sim D}\ell(w,z)$ be finite and convex on $K$ and let $\bar w_T$ be the averaged hypothesis.
Assume the incurred losses and the risk of the averaged hypothesis are integrable over the sample.
For each fixed comparator $u\in K$, write $R_T(u)$ for the expected regret over the sample:

$$
R_T(u)=\mathbb E\left[\sum_{t=1}^T\big(\ell(w_t,z_t)-\ell(u,z_t)\big)\right].
$$

Then

$$
\mathbb E[L_D(\bar w_T)]-L_D(u)\le \frac{R_T(u)}{T}.
$$

## Depends on

- [Online learning on i.i.d. examples](online-learning-on-independent-examples.md)
- [Averaged online hypothesis](averaged-online-hypothesis.md)
- [Expected risk](../generalization-bounds-and-concentration/risk.md)
- [Independent random variables](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Law of a random element](../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Expected value of a random variable](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Euclidean space $\mathbb{R}^n$](../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Convex set](../../../Geometry/convex-geometry/convex-set.md)
- [Convex and strictly convex functions](../../../Analysis/hilbert-spaces/weak-lower-semicontinuity-and-minimization/convex-and-strictly-convex-functions.md)
- [Online convex optimization protocol and projected online gradient descent](online-convex-optimization-algorithms/online-convex-optimization-and-projected-ogd.md): regret against a fixed comparator.

## Proof depends on

- [Conditional mean of the online loss](conditional-mean-of-online-loss.md)
- [Tower property of conditional expectation](../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/tower-property/tower-property.md)
- [Change of variables formula for expected values](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/change-of-variables/expectation-change-of-variables.md)
- [Additivity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Finite Jensen inequality for concave functions](../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/finite-jensen-inequality-for-concave-functions.md): applied to the negative risk.

## Related results

- [Regret](follow-the-leader-and-fictitious-play/regret.md): the finite-action case.
- [Integral risk average le](online-learning/integral-risk-average-le.md): uniformly bounded losses and a pathwise regret bound.

## Sources

- Shai Shalev-Shwartz, [*Online Learning and Online Convex Optimization*](https://www.cs.huji.ac.il/~shais/papers/OLsurvey.pdf), Foundations and Trends in Machine Learning 4(2) (2011), §1.4 (p. 117), (2.1) (p. 119) and §5, averaging case of Theorem 5.1 and Corollary 5.2 (pp. 188–189).
