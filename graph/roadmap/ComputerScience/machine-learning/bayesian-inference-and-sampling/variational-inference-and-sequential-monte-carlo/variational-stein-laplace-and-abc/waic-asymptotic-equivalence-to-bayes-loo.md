# Watanabe's theorem: WAIC is asymptotically equivalent to Bayes leave-one-out cross-validation

For statistical models that may be singular, Bayes leave-one-out cross-validation and the widely applicable information criterion agree to order one over n squared at the ordinary Bayes temperature.

**Theorem (Watanabe).** Let $X_1,\dots,X_n$ be i.i.d. from $q$ and $p(x\mid w)$, $w\in W\subseteq\mathbb{R}^d$, a model with prior $\varphi$, and let $E_w[\cdot]$ and $V_w[\cdot]$ denote posterior mean and variance at temperature $\beta=1$. Assume: $W$ is compact with nonempty interior and boundary given by finitely many analytic inequalities; $\varphi=\varphi_1\varphi_2$ with $\varphi_1\ge0$ analytic and $\varphi_2>0$ smooth; for $f(x,w)=\log(p_0(x)/p(x\mid w))$, with $p_0$ the common density of all minimizers of the log loss, $w\mapsto f(\cdot,w)$ is analytic into $L^s(q)$ for some $s\ge8$; and $E_X[f(X,w)]\ge c\,E_X[f(X,w)^2]$ for $w$ with $E_X[f(X,w)]\le\epsilon$, for some $c,\epsilon>0$. Let $C_n=-\frac1n\sum_i\log E^{(-i)}_w[p(X_i\mid w)]$ be the Bayes leave-one-out loss and

$$
\mathrm{WAIC}_n=-\frac1n\sum_{i=1}^n\log E_w\bigl[p(X_i\mid w)\bigr]+\frac1n\sum_{i=1}^nV_w\bigl[\log p(X_i\mid w)\bigr].
$$

Then $C_n=\mathrm{WAIC}_n+O_P(n^{-2})$, and $E[C_n]=E[G_{n-1}]$ exactly, where $G_m=-E_{X\sim q}\log E_w[p(X\mid w)]$ is the Bayes generalization loss after $m$ observations.

At a general inverse temperature $\beta$ the two quantities share their first two functional-cumulant terms, but their third-order coefficients differ, $(3\beta^2-3\beta+1)/6$ against $1/6$, leaving a difference of order $n^{-3/2}$; the $n^{-2}$ agreement is specific to $\beta=1$. The assumptions cover regular and realizable models, and some singular or unrealizable ones.

## Expansion

Introduce the functional cumulant generating function $F(\alpha)=\frac1n\sum_i\log E_w[p(X_i\mid w)^\alpha]$ and express training loss, WAIC and leave-one-out loss through its derivatives at $\alpha=0,1$. Use resolution of singularities to put the log-likelihood ratio in normal crossing form and derive asymptotic expansions of the posterior functionals in terms of the real log canonical threshold and the singular fluctuation. Compare the expansions term by term to obtain both equivalences.

## Depends on

- [Bayesian information criterion](../../../../../Probability/statistical-estimation/likelihood-and-maximum-likelihood-estimators/bic.md)

## Proof depends on

- [Bayesian information criterion](../../../../../Probability/statistical-estimation/likelihood-and-maximum-likelihood-estimators/bic.md)

## Sources

- S. Watanabe, *Asymptotic equivalence of Bayes cross validation and widely applicable information criterion in singular learning theory*, Journal of Machine Learning Research 11 (2010), 3571–3594, [https://jmlr.org/papers/v11/watanabe10a.html](https://jmlr.org/papers/v11/watanabe10a.html).
