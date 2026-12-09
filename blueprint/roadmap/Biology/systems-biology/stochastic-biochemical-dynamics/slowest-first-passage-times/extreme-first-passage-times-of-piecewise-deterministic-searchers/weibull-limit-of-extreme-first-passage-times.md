# Weibull limit of extreme first passage times

This page concerns $N$ independent searchers whose single first passage time to a target has a positive minimal value $t_0$, as for piecewise deterministic Markov processes with bounded speed. It asks how the fastest of the $N$ first passage times is distributed when $N$ is large, given how one first passage time behaves just above $t_0$.

**Setting.** Let $\tau,\tau_1,\tau_2,\dots$ be i.i.d. first passage times of independent searchers to a target, and $T_N=\min\{\tau_1,\dots,\tau_N\}$ the **extreme (fastest) first passage time**. For a piecewise deterministic Markov process (deterministic motion between random switching events) with bounded speed there is a minimal time $t_0>0$ below which the target cannot be reached, and with positive probability $q$ the searcher reaches it exactly at $t_0$ (moving straight, without switching). Assume

$$
\mathbb P(\tau<t_0)=0,\qquad \mathbb P(\tau=t_0)=q\in[0,1),
$$

and, for some $\alpha,p>0$, as $\varepsilon\to0^+$ either

$$
\text{(i)}\ \ \mathbb P\bigl(t_0<\tau<t_0(1+\varepsilon)\bigr)=(1-q)\alpha\varepsilon^p+o(\varepsilon^p)\quad\text{or}\quad \text{(ii)}\ \ \mathbb P\bigl(t_0<\tau<t_0(1+\varepsilon)\bigr)=(1-q)\alpha\,\varepsilon^p\ln(1/\varepsilon)+o\bigl(\varepsilon^p\ln(1/\varepsilon)\bigr),
$$

where $f(\varepsilon)=o(g(\varepsilon))$ means $f(\varepsilon)/g(\varepsilon)\to0$ as $\varepsilon\to0^+$ and $\ln$ is the natural logarithm. A random variable $X\ge0$ is $\mathrm{Weibull}(1,p)$ (unit scale, shape $p$) if $\mathbb P(X>x)=e^{-x^p}$ for $x\ge0$.

**Theorem.** In distribution, $T_N=t_0\bigl(1+a_N\,\xi_N\,\Sigma_N\bigr)$, where $a_N=(\alpha N)^{-1/p}$ in case (i) and $a_N=(\alpha N\ln N/p)^{-1/p}$ in case (ii), $\xi_N\in\{0,1\}$ is Bernoulli with $\mathbb P(\xi_N=1)=(1-q)^N$, $\Sigma_N\to\mathrm{Weibull}(1,p)$ in distribution (survival function $e^{-x^p}$), and $\xi_N,\Sigma_N$ are independent.

## Expansion

With probability $1-(1-q)^N$ at least one searcher runs straight to the target and $T_N=t_0$ exactly; otherwise all $N$ times exceed $t_0$ and $T_N$ is the minimum of $N$ i.i.d. variables whose distribution near $t_0$ behaves like $\alpha\varepsilon^p$ (times a logarithm in case (ii)). Classical extreme value theory for minima of variables with a power-law lower tail gives the Weibull limit after rescaling by $a_N$.

## Depends on

- [Weibull distribution](../../../../../Probability/distributions/continuous/weibull-distribution/weibull-measure.md)

## Proof depends on

- [Weibull distribution](../../../../../Probability/distributions/continuous/weibull-distribution/weibull-measure.md)

## Sources

- S. D. Lawley, "Extreme first passage times of piecewise deterministic Markov processes", arXiv:1912.03438 (2019), Theorem 2 (Section 3), <https://doi.org/10.48550/arXiv.1912.03438>.
