# Pharoah's log-normal distribution of polygenic risk

If risk is proportional to the exponential of a normal log-risk score, cases have the score shifted by its variance; for the bounded risk $\min(1,ce^S)$ this holds in the rare-disease limit, giving the fraction of cases from the top risk percentiles.

Let $S\sim N(\mu,\sigma^2)$, $\sigma>0$, be a polygenic log-risk score and let disease risk be $\Pr(D=1\mid S)=\min(1,c\,e^{S})$ with $c>0$.

**Theorem (Pharoah et al., 2002).** Under the hypotheses above, as $c\to0$ the conditional law of $S$ given $D=1$ converges in total variation to

$$
N(\mu+\sigma^2,\sigma^2),
$$

the exponential tilt of $N(\mu,\sigma^2)$; hence the fraction of cases arising from the top fraction $q$ of the population tends to $1-\Phi(z_{1-q}-\sigma)$ with $z_{1-q}=\Phi^{-1}(1-q)$. The tilt identity is exact for weights proportional to $e^S$, but the unbounded risk $ce^S$ is not a probability model.

## Depends on

None.

## Proof depends on

- [Liability-scale R² of a jointly Gaussian score from its observed R²](../liability-scale-heritability-from-ld-score-regre/corr-sq-liability-eq.md)
- [Empirical AUC equals the Mann–Whitney statistic with ties](../../../../Probability/hypothesis-testing/mann-whitney-statistic-and-roc-area/empirical-auc-eq-mann-whitney-u.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Multiplicative risk model and log-normal approximation.
2. Exponential tilting giving the case distribution.
3. Concentration of cases in high-risk percentiles.

## Sources

- [P. D. P. Pharoah, A. Antoniou, M. Bobrow, R. L. Zimmern, D. F. Easton and B. A. J. Ponder, *Polygenic susceptibility to breast cancer and implications for prevention*, Nature Genetics 31 (2002), 33-36](https://doi.org/10.1038/ng853)
