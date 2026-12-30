# Accepted mass and error at Chow's rejection threshold

Let $X$ and $Y$ be random elements on the same probability space, with $X$ taking values in a measurable space $\mathcal X$ and $Y$ in the discrete label set $\{1,\ldots,K\}$ for an integer $K\ge 1$. Fix a regular conditional distribution of $Y$ given $X$ with measurable label probabilities $p_k(x)=\mathbb P(Y=k\mid X=x)$. Let $M(x)=\max_{1\le k\le K}p_k(x)$ and let $h(x)$ be the least maximizing label. The maps $M$ and $h$ are measurable.

Write $Z=1-M(X)$, $R(u)=\mathbb P(Z>u)$ for real $u$, and $\mu$ for the Lebesgue–Stieltjes measure of $1-R$. For $0\le t\le 1-1/K$, Chow's rule reports $h(X)$ when $Z\le t$ and rejects when $Z>t$. Write $E(t)=\mathbb P(h(X)\ne Y,\ Z\le t)$ for its unconditional probability of an accepted error.

The rule accepts the entire event $Z=t$. Its probability and its contribution to $E(t)$ satisfy

$$
\mathbb P(Z=t)=\mu(\{t\})=R(t^-)-R(t),\qquad
\mathbb P(h(X)\ne Y,\ Z=t)=t\,\mu(\{t\}),
$$

where $R(t^-)$ is the left limit of $R$ at $t$.

An atom at zero is always accepted and contributes no error. Thus $E(0)=0$ and $R(0)=1-\mu(\{0\})$. At the upper endpoint $R(1-1/K)=0$. For $K=1$ the only threshold is zero and $E(0)=R(0)=0$.

## Expansion

Formalize the boundary mass and error formulas for arbitrary posterior laws, including both endpoints and the single-label case. Allow posterior ties and do not assume a density.

## Depends on

- [Recovering Chow's error from the rejection curve by Stieltjes integration](chow-error-stieltjes-integral.md)
- [Error, rejection and risk in selective classification](selective-classification-risk.md)
- [Chow's posterior threshold rule](chow-posterior-threshold.md)
- [Regular conditional distribution (kernel form)](../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Law of a random element](../../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Construction of measures on ℝ](../../../../Probability/foundations/probability-measures-from-distribution-functions/stieltjes-measure-construction.md)

## Proof depends on

- [Expected 0-1 loss of a fixed prediction](../../supervised-learning/bayes-classifier/lintegral-zero-one-loss.md)
- [The conditional expectation has the integrals of the function over the conditioning σ-field](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)
- [Atoms are the jumps of the cdf](../../../../Probability/distributions/distribution-functions/cumulative-distribution-function/measure-singleton-eq-cdf-sub-left-lim.md)
- [Integral of a constant on a set](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md)

## Sources

- The error identity and endpoint formulas are derived here.
- Interval convention: `stieltjes_measure_construction` in `library/MathlibExt/Probability/StieltjesMeasureConstruction.lean`.
- Reject option convention: C. K. Chow, [*On optimum recognition error and reject tradeoff*](https://doi.org/10.1109/TIT.1970.1054406), IEEE Transactions on Information Theory 16(1) (1970), §§II–III (not read; unverified).
- Error, rejection and threshold conventions: H. Narasimhan, A. K. Menon, W. Jitkrittum and S. Kumar, [*Plugin estimators for selective classification with out-of-distribution detection*](https://proceedings.iclr.cc/paper_files/paper/2024/file/d78d68cae595fabadd187b583ee8708e-Paper-Conference.pdf), ICLR 2024 proceedings, §2, p. 3, (1) and §3.1, p. 4, (6) (not read; unverified).
