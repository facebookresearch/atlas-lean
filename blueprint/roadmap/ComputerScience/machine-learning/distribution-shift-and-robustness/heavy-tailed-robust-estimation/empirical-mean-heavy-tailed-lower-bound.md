# Failure of the empirical mean under finite variance

Catoni's lower bound shows that Chebyshev's polynomial tail bound for the empirical mean is essentially sharp over finite-variance distributions: for every $n \ge 1$, $v > 0$, and $\eta > \sqrt{v}/n$, a three-point mean-zero variance-$v$ law forces $\mathbb{P}(\hat{\mu}_n \ge \eta) \ge \frac{v}{2 n \eta^2}(1 - \frac{v}{n^2 \eta^2})^{n-1}$.

Let $n \ge 1$ be an integer, let $v > 0$, and let $\eta > 0$ satisfy $v < n^2 \eta^2$. Consider the symmetric three-point probability distribution $P$ on $\{-n\eta, 0, n\eta\}$ with mean $\mathbb{E}[X] = 0$ and variance $\operatorname{Var}(X) = v$ given by

$$
\mathbb{P}(X = n\eta) = \mathbb{P}(X = -n\eta) = \frac{v}{2 n^2 \eta^2}, \qquad \mathbb{P}(X = 0) = 1 - \frac{v}{n^2 \eta^2}.
$$

The page assumes $v < n^2 \eta^2$; Catoni's Proposition 6.2 is stated for every deviation level $\eta > 0$.

Then for $n$ i.i.d. observations $X_1, \dots, X_n \sim P$, the empirical mean $\hat{\mu}_n = \frac{1}{n} \sum_{i=1}^n X_i$ satisfies (Catoni Proposition 6.2)

$$
\mathbb{P}(\hat{\mu}_n \ge \eta) = \mathbb{P}(\hat{\mu}_n \le -\eta) \ge \frac{v}{2 n \eta^2} \left(1 - \frac{v}{n^2 \eta^2}\right)^{n - 1}.
$$

Indeed, the event that one sample equals $+n\eta$ and the remaining $n - 1$ samples equal $0$ gives $\hat{\mu}_n = \eta$ with probability $n \cdot \frac{v}{2 n^2 \eta^2} \bigl(1 - \frac{v}{n^2 \eta^2}\bigr)^{n-1}$. As noted by Devroye, Lerasle, Lugosi, and Oliveira (Section 2.3.1), this implies that for fixed variance $v > 0$ and small confidence parameter $\delta$, the empirical mean is not a sub-Gaussian estimator over the class of distributions with variance $v$, and Chebyshev's tail bound cannot be essentially improved.

## Expansion

Statement prerequisites:

- [Chebyshev's inequality](../../../../Probability/moments/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)
- [Variance of the sample mean](../../../../Probability/distributions/continuous/continuous-distributions-sampling-identities-and/variance-sample-mean.md)

Proof prerequisites:

- [Variance of the sample mean](../../../../Probability/distributions/continuous/continuous-distributions-sampling-identities-and/variance-sample-mean.md)

## Sources

- O. Catoni, *Challenging the empirical mean and empirical variance: a deviation study*, Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 48(4) (2012), 1148–1185, Proposition 6.2. <https://doi.org/10.1214/11-AIHP454>
- L. Devroye, M. Lerasle, G. Lugosi, and R. I. Oliveira, *Sub-Gaussian mean estimators*, The Annals of Statistics 44(6) (2016), 2695–2725, Section 2.3.1. <https://doi.org/10.1214/16-AOS1440>
