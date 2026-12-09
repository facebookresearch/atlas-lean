# Mean fastest escape time of 3d run and tumble

This page concerns $N$ independent three-dimensional run-and-tumble searchers that start at the center of a ball and move at constant speed, choosing a new direction at random times. It asks how one searcher's escape time behaves just above its minimal value, and how long, on average, the first of the $N$ searchers takes to leave the ball when $N$ is large.

**Setting.** $N$ independent searchers start at the center of the ball of radius $L$ in $\mathbb R^3$, move at speed $v$ in a uniformly random direction, and tumble at rate $\lambda$: at the times of a Poisson process of rate $\lambda$ a searcher picks a new direction, uniform and independent of the past. Let $\tau$ be the first time a searcher leaves the ball, $\tau_1,\dots,\tau_N$ the i.i.d. escape times of the $N$ searchers, and $T_N^{3d}=\min\{\tau_1,\dots,\tau_N\}$. Put $\rho=\lambda L/v$, $t_0=L/v$ (the minimal escape time) and $q=e^{-\rho}=\mathbb P(\tau=t_0)$ (the probability of running straight out without tumbling). Condition (ii) with exponent $p>0$ means that for some $\alpha>0$, $\mathbb P\bigl(t_0<\tau<t_0(1+\varepsilon)\bigr)=(1-q)\alpha\,\varepsilon^p\ln(1/\varepsilon)+o\bigl(\varepsilon^p\ln(1/\varepsilon)\bigr)$ as $\varepsilon\to0^+$, where $\ln$ is the natural logarithm and $o(\varepsilon^p\ln(1/\varepsilon))$ denotes a term whose ratio to $\varepsilon^p\ln(1/\varepsilon)$ tends to $0$. The sign $\approx$ means equality up to terms of higher order as $N\to\infty$.

**Theorem.** In 3d, (ii) holds with $p=1$. Consequently $\mathbb E[T_N^{3d}]\approx\frac Lv\Bigl[1+\frac{(1-e^{-\rho})^{N+1}}{\rho e^{-\rho}}\frac1{N\ln N}\Bigr]$.

## Expansion

For run and tumble, $\tau\in(t_0,t_0(1+\varepsilon))$ requires a tumble early or late enough that the detour costs at most $\varepsilon t_0$; in 3d a logarithmic correction appears. Diffusion approximations of run-and-tumble motion have no minimal time and predict $T_N\to0$, which is unphysical for large $N$.

## Depends on

None.

## Proof depends on

- [Weibull limit of extreme first passage times](weibull-limit-of-extreme-first-passage-times.md)
- [Moments of extreme first passage times](moments-of-extreme-first-passage-times.md)

## Sources

- S. D. Lawley, "Extreme first passage times of piecewise deterministic Markov processes", arXiv:1912.03438 (2019), Section 6 (three-dimensional run and tumble) and the run-and-tumble summary in Section 2, <https://doi.org/10.48550/arXiv.1912.03438>.
