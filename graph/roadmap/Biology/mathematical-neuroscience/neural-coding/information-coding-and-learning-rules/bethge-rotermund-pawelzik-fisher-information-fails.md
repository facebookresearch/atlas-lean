# Bethge-Rotermund-Pawelzik failure of Fisher information for short-time coding

For short observation windows the inverse Fisher information is a poor guide to population coding: in the dense-population limit Fisher information favours ever narrower tuning, yet for every finite population and window the mean squared error is minimized at a positive tuning width.

Let the stimulus $\theta$ have a continuous density $\pi$ on $[0, 1]$ that is positive on $(0,1)$, so its variance $V_\pi$ is finite and positive. Let $N$ Poisson neurons, conditionally independent given $\theta$, have tuning curves $f_i(\theta) = r_{\max}\exp\big(-(\theta - \theta_i)^2/(2 w^2)\big)$ with $r_{\max} > 0$, width $w > 0$ and centres $\theta_i = (i - 1/2)/N$, and let spikes be counted in a window of length $T > 0$. Let $\mathrm{MMSE}(w)$ be the Bayes mean squared error of $\theta$ given the counts, and $J(w, \theta) = \sum_i f_i'(\theta)^2 / f_i(\theta)$ the Fisher information per unit time.

**Theorem (Bethge, Rotermund and Pawelzik, 2002).** Under the hypotheses above, at fixed $w > 0$ and $\theta \in (0,1)$,

$$
\lim_{N \to \infty} \frac{J(w, \theta)}{N} = \int_0^1 \frac{r_{\max} (\theta - s)^2}{w^4}\, e^{-(\theta - s)^2/(2w^2)}\, ds \ \sim\ \frac{\sqrt{2\pi}\, r_{\max}}{w} \quad (w \to 0) ,
$$

so in the dense-population limit Fisher information favours arbitrarily narrow tuning. In contrast, for every fixed $N \ge 1$ and $T > 0$ the map $w \mapsto \mathrm{MMSE}(w)$ is continuous on $(0, \infty)$ and tends to $V_\pi$ as $w \to 0$ and as $w \to \infty$; if moreover the conditional mean $\mathbb{E}[\theta \mid \text{counts}]$ is not almost surely constant for some width $w_1$, then $\mathrm{MMSE}(w_1) < V_\pi$ and the minimum is attained at some $0 < w^\ast(T, N) < \infty$. The informativeness condition can fail: for $N = 1$ and a prior symmetric about $1/2$ the conditional mean is $1/2$ for every $w$. The authors show further that $w^\ast$ depends on $T$ and that for few expected spikes the MMSE is far from the Cramer-Rao value $1/(T J)$.

## Depends on

None.

## Proof depends on

- [Fisher information](../../../../Probability/statistical-estimation/fisher-information-and-the-cram-r-rao-bound/fisher-information.md)
- [Cramér–Rao inequality](../../../../Probability/statistical-estimation/fisher-information-and-the-cram-r-rao-bound/cramer-rao.md)
- [Cramér–Rao decoding variance lower bound for Poisson neural populations](../population-coding-and-fisher-information/population-decoding-cramer-rao-bound.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Bayesian mean squared error of a conditionally independent Poisson population with Gaussian tuning on a bounded stimulus interval.
2. Dense-population limit of the Fisher information at fixed width and its small-width asymptotics.
3. Limits of the MMSE at small and large width, the informativeness condition, and existence and window dependence of the optimal width.

## Sources

- [M. Bethge, D. Rotermund and K. Pawelzik, *Optimal short-term population coding: when Fisher information fails*, Neural Comput. 14 (2002), 2317-2351](https://doi.org/10.1162/08997660260293247)
