# Recovering Chow's error from the rejection curve by Stieltjes integration

Let $X$ and $Y$ be random elements on a common probability space, with $X$ taking values in a measurable space $\mathcal X$ and $Y$ in the discrete set $\{1,\ldots,K\}$ for an integer $K\ge 1$. Fix a regular conditional distribution of $Y$ given $X$ with measurable probabilities $p_k(x)=\mathbb P(Y=k\mid X=x)$. Write $M(x)=\max_{1\le k\le K}p_k(x)$ and let $h(x)$ be the least label attaining this maximum. Both maps are measurable.

Put $Z=1-M(X)$ and define $R(u)=\mathbb P(Z>u)$ for all real $u$. The Lebesgue–Stieltjes measure $\mu$ of $1-R$ is the law of $Z$. For all real $a < b$ it satisfies

$$
\mu((a,b])=R(a)-R(b).
$$

For $0\le t\le 1-1/K$, Chow's rule predicts $h(X)$ when $Z\le t$ and rejects otherwise. Its unconditional probability of an accepted error is

$$
E(t)=\mathbb P(h(X)\ne Y,\ Z\le t)=\int_{(0,t]}s\,\mu(ds).
$$

At $t=0$ the integral is over the empty set, even if $Z$ has an atom at zero. This is the only threshold for $K=1$.

## Expansion

Formalize the identification of the Stieltjes measure and the error identity for arbitrary posterior laws. Allow tied maximizers and atoms at the threshold, without assuming a density.

## Depends on

- [Error, rejection and risk in selective classification](selective-classification-risk.md)
- [Chow's posterior threshold rule](chow-posterior-threshold.md)
- [Regular conditional distribution (kernel form)](../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Law of a random element](../../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Construction of measures on ℝ](../../../../Probability/foundations/probability-measures-from-distribution-functions/stieltjes-measure-construction.md)
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Expected 0-1 loss of a fixed prediction](../../supervised-learning/bayes-classifier/lintegral-zero-one-loss.md)
- [The conditional expectation has the integrals of the function over the conditioning σ-field](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)
- [Change of variables formula for expected values](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/change-of-variables/expectation-change-of-variables.md)
- [Mass of a half-open interval via the cdf](../../../../Probability/distributions/distribution-functions/cumulative-distribution-function/measure-ioc-eq-of-real-cdf.md)

## Sources

- The error identity and endpoint formulas are derived here.
- Interval convention: `stieltjes_measure_construction` in `library/MathlibExt/Probability/StieltjesMeasureConstruction.lean`.
- Reject option convention: C. K. Chow, [*On optimum recognition error and reject tradeoff*](https://doi.org/10.1109/TIT.1970.1054406), IEEE Transactions on Information Theory 16(1) (1970), §§II–III (not read; unverified).
- Error, rejection and threshold conventions: H. Narasimhan, A. K. Menon, W. Jitkrittum and S. Kumar, [*Plugin estimators for selective classification with out-of-distribution detection*](https://proceedings.iclr.cc/paper_files/paper/2024/file/d78d68cae595fabadd187b583ee8708e-Paper-Conference.pdf), ICLR 2024 proceedings, §2, p. 3, (1) and §3.1, p. 4, (6) (not read; unverified).
