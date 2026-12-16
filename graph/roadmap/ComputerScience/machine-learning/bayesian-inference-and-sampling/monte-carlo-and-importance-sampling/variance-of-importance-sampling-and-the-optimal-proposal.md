# Variance of importance sampling and the optimal proposal

Let $p$ be a probability density on $D \subseteq \mathbb{R}^d$ (with $p = 0$ off $D$), let $f$ be a real function with $f p$ integrable, and let $\mu = \int_D f(x) p(x)\,dx$. Let $q$ be a probability density on $\mathbb{R}^d$ with $q(x) > 0$ whenever $f(x)p(x) \ne 0$, and let $Q = \{x : q(x) > 0\}$. For an integer $n \ge 1$, the [importance sampling estimate](is-estimate.md) from $X_1, \dots, X_n$ independent with density $q$ is

$$\hat\mu_q = \frac1n \sum_{i=1}^n \frac{f(X_i)\, p(X_i)}{q(X_i)}.$$

**Theorem.**

1. $\mathbb{E}_q[\hat\mu_q] = \mu$ and $\operatorname{Var}_q(\hat\mu_q) = \sigma_q^2 / n$, where

    $$\sigma_q^2 = \int_Q \frac{(f(x)p(x))^2}{q(x)}\,dx - \mu^2 \in [0, \infty].$$

2. Suppose $\int |f| p > 0$ and let $q^*(x) = |f(x)| p(x) / \int_D |f| p$. Then $\sigma_{q^*}^2 = \bigl(\int_D |f| p\bigr)^2 - \mu^2$, and $\sigma_{q^*}^2 \le \sigma_q^2$ for every density $q$ as above. In particular, if $f \ge 0$ almost everywhere on $\{p > 0\}$ and $\mu > 0$, then $q^* = f p / \mu$ has $\sigma_{q^*}^2 = 0$.

Unbiasedness and the second-moment formula are Kroese's (6.11)–(6.12) and (6.17); §6.1 gives the independent sample-mean variance. His §6.5.1 presents $q^*$ as the minimum-variance density. Evaluating the second moment at that density gives the displayed value of $\sigma_{q^*}^2$.

The optimal density is generally not directly usable because its normalizer is an unknown integral. Kroese's guidance is to choose $q$ close to $q^* \propto |f|p$, with tails no lighter than those of the nominal density $p$ and preferably a bounded likelihood ratio $p/q$; the second-moment integral determines whether a proposed choice has finite variance.

## Depends on

- [Importance-sampling estimate](is-estimate.md)

## Proof depends on

- [Importance sampling is unbiased](integral-is-estimate.md)
- [Variance of the sample mean of i.i.d. samples](../../../../Probability/laws-of-large-numbers/variance-of-the-sample-mean/variance-sample-mean-of-iid.md), applied to the i.i.d. variables $f(X_i)p(X_i)/q(X_i)$, which are square integrable exactly when $\sigma_q^2 < \infty$ (otherwise both sides of $\operatorname{Var}_q(\hat\mu_q) = \sigma_q^2/n$ are infinite).
- [Cauchy–Schwarz inequality](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md), applied in $L^2(q)$.

## Sources

- D. P. Kroese, *Monte Carlo Methods*, lecture notes for the 2011 Summer School of the Australian Mathematical Sciences Institute, The University of Queensland, <https://people.smp.uq.edu.au/DirkKroese/mccourse.pdf>: §6.1, p. 104 (variance of an independent sample mean); §6.5, pp. 113–115, the support condition, unbiased estimator (6.10)–(6.12) and weighted second moment (6.17); §6.5.1, the optimal proposal (6.14)–(6.15), zero-variance case (6.16) and tail guidance. The displayed variance uses the weighted sample's second moment and mean; substituting the stated optimal proposal into that second moment gives the optimal variance.
