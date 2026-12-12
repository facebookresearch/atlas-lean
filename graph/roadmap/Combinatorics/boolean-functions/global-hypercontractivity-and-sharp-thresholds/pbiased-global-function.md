# Measure globalness on the p-biased cube

Let $n,r\in\mathbb{N}$, let $0<p<1$, and let $\mu_p$ be the Bernoulli product measure on $\{0,1\}^n$ with probability $p$ of $1$ in each coordinate. For a Boolean function $f:\{0,1\}^n\to\{0,1\}$ and $J\subseteq [n]$, write $f_{J\to 1}$ for the restriction obtained by fixing every coordinate in $J$ to $1$.

The function $f$ is **$(r,\delta)$-measure-global** if, for every $J\subseteq[n]$ with $|J|\le r$,

$$
\mu_p\bigl(f_{J\to 1}=1\bigr)\le \mu_p(f=1)+\delta.
$$

The empty set is included among the choices of $J$, so this condition forces $\delta\ge 0$.

## Remarks

The source's claims beyond the statement above. Keevash, Lifshitz, Long and Minzer describe the companion condition as follows: “The second condition is a bound on generalised influences $I_S(f)$ for small sets $S$” (§4, “Equivalence between globalness notions”). See [generalized influence on the p-biased cube](generalized-influence.md) and its [derivative-moment formula](generalized-influence-eq-derivative.md).

## Sources

- P. Keevash, N. Lifshitz, E. Long, D. Minzer, "Hypercontractivity for global functions and sharp thresholds", *Journal of the American Mathematical Society* 37 (2024), 245–279, arXiv:1906.05568, Definition 4.1.
