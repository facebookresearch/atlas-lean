# Log-series as the maximum relative entropy abundance distribution

**Setting.** A species abundance distribution is a sequence $P(n) \ge 0$, $n = 1, 2, \dots$, with $\sum_n P(n) = 1$, where $P(n)$ is the probability that a species present in the community has $n$ individuals; its mean abundance is $\bar n = \sum_n n\,P(n)$. For a scale $c > 0$, its relative entropy with respect to the improper Jeffreys reference $P_\pi(n) = c/n$ is

$$\Delta H_c[P] = -\sum_{n \ge 1} P(n)\log\frac{P(n)}{c/n},$$

with $0 \log 0 = 0$.

**Theorem (log-series).** For every $\bar n > 1$ there is a unique $\omega \in (0, 1)$ with

$$\bar n = \frac{-\omega}{(1-\omega)\log(1-\omega)},$$

and $\omega = e^{-\lambda_1}$ for some $\lambda_1 > 0$. Fisher's log-series

$$P(n) = \phi\,\frac{\omega^n}{n}, \qquad \phi = \frac{-1}{\log(1-\omega)},$$

is a species abundance distribution with mean abundance $\bar n$. For every $c > 0$, the series defining $\Delta H_c[Q]$ converges absolutely for every species abundance distribution $Q$ with mean abundance $\bar n$, and $\Delta H_c[Q] \le \Delta H_c[P]$, with equality only for $Q = P$.

## Remarks

The source's claims beyond the statement above. "The distribution {P(n)} that maximizes ΔH while satisfying J constraints can be readily found using Lagrange's operator" (Eqs. (12)–(13)). "Only for this distribution spatial scale does not affect abundance, and abundance gives no information about spatial scale" (Eq. (7); Appendix B, Theorems 1–2).

## Sources

- S. Pueyo, F. He, T. Zillio, "The maximum entropy formalism and the idiosyncratic theory of biodiversity", Ecology Letters 10(11) (2007) 1017–1028, Eqs. (7) and (10)–(14) and the parameter equations after Eq. (14), <https://doi.org/10.1111/j.1461-0248.2007.01096.x>, PMCID PMC2121135. The source writes Eq. (14) as $P(n) = \phi\,e^{-\omega n}/n$, with the multipliers of Eq. (13) in $\exp\big(\sum_j \lambda_j h_j - 1\big)$: the $\omega$ here is its $e^{-\omega}$, $\lambda_1$ here is its $\omega$, and the equation for $\bar n$ rewrites its parameter equations after Eq. (14).
- R. A. Fisher, A. S. Corbet, C. B. Williams, "The relation between the number of species and the number of individuals in a random sample of an animal population", J. Anim. Ecol. 12 (1943) 42–58, for the log-series parametrization.
