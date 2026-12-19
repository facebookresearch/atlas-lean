# Conditional mean of the online loss

In the i.i.d. online protocol with $T\ge 1$ rounds, example law $D$ and loss $\ell$, fix $1\le t\le T$.
Let $w_t$ be the choice made before seeing $z_t$, and assume $\ell(w_t,z_t)$ is integrable.
Given the history before round $t$, its conditional mean is the risk $L_D(w_t)$:

$$
\mathbb E[\ell(w_t,z_t)\mid\mathcal F_{t-1}]=L_D(w_t)\quad\text{almost surely},
\qquad \mathcal F_{t-1}=\sigma(z_1,\ldots,z_{t-1}).
$$

## Depends on

- [Online learning on i.i.d. examples](online-learning-on-independent-examples.md)
- [Expected risk](../generalization-bounds-and-concentration/risk.md)
- [Past Sigma](online-learning/past-sigma.md)
- [Expected value of a random variable](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Conditional expectation given a σ-field](../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Indep Fun of measurable past](online-learning/indep-fun-of-measurable-past.md)
- [Joint law of a finite independent family of random variables](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)
- [Change of variables formula for expected values](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/change-of-variables/expectation-change-of-variables.md)
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)

## Sources

- Shai Shalev-Shwartz, [*Online Learning and Online Convex Optimization*](https://www.cs.huji.ac.il/~shais/papers/OLsurvey.pdf), Foundations and Trends in Machine Learning 4(2) (2011), §5, proof of Theorem 5.1, conditioning step after (5.2), p. 188.
- Rick Durrett, [*Probability: Theory and Examples*](https://sites.math.duke.edu/~rtd/PTE/PTE5_011119.pdf), author’s version 5 (11 January 2019), Example 4.1.7, pp. 209–210, with the history and the next example as the independent pair.
