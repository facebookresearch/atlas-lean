# Variance of importance sampling and the optimal proposal

Let $p$ be a probability density on $D \subseteq \mathbb{R}^d$ (with $p = 0$ off $D$), let $f$ be a real function with $f p$ integrable, and let $\mu = \int_D f(x) p(x)\,dx$. Let $q$ be a probability density on $\mathbb{R}^d$ with $q(x) > 0$ whenever $f(x)p(x) \ne 0$, and let $Q = \{x : q(x) > 0\}$. The [importance sampling estimate](is-estimate.md) from $X_1, \dots, X_n$ independent with density $q$ is

$$\hat\mu_q = \frac1n \sum_{i=1}^n \frac{f(X_i)\, p(X_i)}{q(X_i)}.$$

**Theorem.**

1. $\mathbb{E}_q[\hat\mu_q] = \mu$ and $\operatorname{Var}_q(\hat\mu_q) = \sigma_q^2 / n$, where

    $$\sigma_q^2 = \int_Q \frac{(f(x)p(x))^2}{q(x)}\,dx - \mu^2 = \int_Q \frac{\bigl(f(x)p(x) - \mu q(x)\bigr)^2}{q(x)}\,dx \in [0, \infty],$$

    The first integral may be taken over $D$ instead of $Q$ (with the convention $0/0 = 0$, since $fp = 0$ off $D$ and wherever $q = 0$). The second may be taken over $D$ only when $\mu = 0$ or $q$ puts all its mass on $D$: on $Q \setminus D$ its integrand is $\mu^2 q$. The source's remark that $Q$ may be replaced by $D$ in both integrals is corrected here.

2. (Kahn–Marshall.) Suppose $\int |f| p > 0$ and let $q^*(x) = |f(x)| p(x) / \int_D |f| p$. Then $\sigma_{q^*}^2 = \bigl(\int_D |f| p\bigr)^2 - \mu^2$, and $\sigma_{q^*}^2 \le \sigma_q^2$ for every density $q$ as above. In particular, if $f \ge 0$ almost everywhere on $\{p > 0\}$ and $\mu > 0$, then $q^* = f p / \mu$ has $\sigma_{q^*}^2 = 0$.

**Proof.** Unbiasedness is [unbiasedness of importance sampling](integral-is-estimate.md); the variance of an average of $n$ independent copies is $1/n$ times the variance of one, and $\operatorname{Var}_q(f p / q) = \int_Q (fp)^2/q - \mu^2$, which rearranges to the second integral. For optimality, by the Cauchy–Schwarz inequality,

$$\Bigl(\int_D |f| p\Bigr)^2 = \Bigl(\mathbb{E}_q \frac{|f(X)| p(X)}{q(X)}\Bigr)^2 \le \mathbb{E}_q\Bigl[\frac{f(X)^2 p(X)^2}{q(X)^2}\Bigr] = \mu^2 + \sigma_q^2,$$

while direct substitution gives $\mu^2 + \sigma_{q^*}^2 = (\int_D |f| p)^2$.

The optimal density is unusable as it stands, since its normalizer is the integral being sought, but it says what a good proposal looks like: roughly proportional to $|f| p$, with tails at least as heavy as those of $f p$, because small values of $q$ in the denominator of $\sigma_q^2$ magnify any lack of proportionality. When $f p$ changes sign, the optimum $q^*$ has positive variance.

## Depends on

- [Importance-sampling estimate](is-estimate.md)

## Proof depends on

- [Importance sampling is unbiased](integral-is-estimate.md)
- [Variance of the sample mean of i.i.d. samples](../../../../Probability/laws-of-large-numbers/variance-of-the-sample-mean/variance-sample-mean-of-iid.md), applied to the i.i.d. variables $f(X_i)p(X_i)/q(X_i)$, which are square integrable exactly when $\sigma_q^2 < \infty$ (otherwise both sides of $\operatorname{Var}_q(\hat\mu_q) = \sigma_q^2/n$ are infinite).
- [Cauchy–Schwarz inequality](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md), applied in $L^2(q)$.

## Sources

- A. B. Owen, *Monte Carlo theory, methods and examples*, Chapter 9 (Importance sampling), <https://artowen.su.domains/mc/Ch-var-is.pdf>: §9.1 (Basic importance sampling), the support condition and equations (9.1)–(9.3), Theorem 9.1 with equation (9.4) and its proof, the zero-variance density for $f \ge 0$, and the proof that $q^* \propto |f| p$ is optimal (Kahn and Marshall, 1953) by the Cauchy–Schwarz inequality.
