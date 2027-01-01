# Lower tail of a weighted sum of fair bits

Let $(a_n)$ be a nonincreasing sequence of positive numbers tending to zero with $a_1\le 1/16$. Let $p_1\ge p_2\ge\cdots>0$ sum to one and satisfy the [tail conditions](slow-rate-atom-masses.md): $S_n=\sum_{j>n}p_j\ge\max\{8a_n,32n p_{n+1}\}$ for all $n\ge 1$.

Let $B_1,B_2,\ldots$ be independent random variables taking values $0$ and $1$ with probability $1/2$ each. For every integer $n\ge 1$,

$$
\mathbb P\left(\sum_{j>n}p_j B_j<2a_n\right)
\le \exp\left(-\frac{S_n}{16p_{n+1}}\right)
\le e^{-2n}.
$$

## Depends on

- [Atom masses and tail conditions](slow-rate-atom-masses.md)
- [Bernoulli distribution](../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/bernoulli-and-two-point-distributions/bernoulli-measure.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [Markov's inequality](../../../../Probability/stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)
- [The integral of a product of independent functions](../../../../Probability/foundations/independence-and-zero-one-laws/the-integral-of-a-product-of-independent-functio/the-integral-of-a-product-of-independent-functio.md)
- [Dominated convergence for nonnegative functions](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)

## Sources

- L. Devroye, L. Györfi and G. Lugosi, [*A Probabilistic Theory of Pattern Recognition*](https://luc.devroye.org/LucDevroye+LaszloGyorfi+GaborLugosi-AProbabilisticTheoryOfPatternRecognition-10.1007_978-1-4612-0711-5-1996.pdf#page=129), Springer (1996), §7.2, proof of Theorem 7.2, p. 117 (Chernoff bound for the weighted tail).
