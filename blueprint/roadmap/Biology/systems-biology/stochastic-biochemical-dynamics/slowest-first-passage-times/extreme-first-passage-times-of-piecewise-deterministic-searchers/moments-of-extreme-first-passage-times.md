# Moments of extreme first passage times

This page concerns the moments of the fastest first passage time $T_N$ of $N$ independent searchers whose single first passage time has a positive minimal value $t_0$. It asks when the convergence in distribution of the rescaled $T_N$ carries over to its moments, and what the moments of $T_N-t_0$ are for large $N$.

**Setting.** Let $\tau,\tau_1,\tau_2,\dots$ be i.i.d. first passage times of independent searchers to a target, and $T_N=\min\{\tau_1,\dots,\tau_N\}$ the **extreme (fastest) first passage time**. Assume $\mathbb P(\tau<t_0)=0$ and $\mathbb P(\tau=t_0)=q\in[0,1)$ for a minimal time $t_0>0$, and, for some $\alpha,p>0$, as $\varepsilon\to0^+$ either

$$
\text{(i)}\ \ \mathbb P\bigl(t_0<\tau<t_0(1+\varepsilon)\bigr)=(1-q)\alpha\varepsilon^p+o(\varepsilon^p)\quad\text{or}\quad \text{(ii)}\ \ \mathbb P\bigl(t_0<\tau<t_0(1+\varepsilon)\bigr)=(1-q)\alpha\,\varepsilon^p\ln(1/\varepsilon)+o\bigl(\varepsilon^p\ln(1/\varepsilon)\bigr).
$$

By [Weibull limit of extreme first passage times](weibull-limit-of-extreme-first-passage-times.md), in distribution $T_N=t_0\bigl(1+a_N\,\xi_N\,\Sigma_N\bigr)$, where $a_N=(\alpha N)^{-1/p}$ in case (i) and $a_N=(\alpha N\ln N/p)^{-1/p}$ in case (ii), $\xi_N\in\{0,1\}$ is Bernoulli with $\mathbb P(\xi_N=1)=(1-q)^N$, $\Sigma_N\to\mathrm{Weibull}(1,p)$ in distribution (survival function $e^{-x^p}$), and $\xi_N,\Sigma_N$ are independent. Here $m$ is the order of the moment, $\Gamma(z)=\int_0^\infty u^{z-1}e^{-u}\,du$ is the gamma function, and $f(N)=o(g(N))$ means $f(N)/g(N)\to0$ as $N\to\infty$.

**Theorem.** If moreover $\mathbb E[T_N]<\infty$ for some $N$, then $\mathbb E[\Sigma_N^m]\to\Gamma(1+m/p)$ as $N\to\infty$ for every $m\ge0$, and for every $m>0$, $\mathbb E\bigl[(T_N-t_0)^m\bigr]=(1-q)^N\,(t_0a_N)^m\,\Gamma(1+m/p)+o\bigl((1-q)^N(t_0a_N)^m\bigr)$ as $N\to\infty$.

## Expansion

The convergence in law of $\Sigma_N$ comes from the Weibull limit; uniform integrability (from finiteness of one moment) upgrades convergence in law to convergence of moments, and $\Gamma(1+m/p)$ is the $m$-th moment of $\mathrm{Weibull}(1,p)$.

## Depends on

- [Weibull limit of extreme first passage times](weibull-limit-of-extreme-first-passage-times.md)

## Proof depends on

- [Weibull limit of extreme first passage times](weibull-limit-of-extreme-first-passage-times.md)
- [Weibull distribution](../../../../../Probability/distributions/continuous/weibull-distribution/weibull-measure.md)

## Sources

- S. D. Lawley, "Extreme first passage times of piecewise deterministic Markov processes", arXiv:1912.03438 (2019), Theorem 4 (Section 3), <https://doi.org/10.48550/arXiv.1912.03438>.
