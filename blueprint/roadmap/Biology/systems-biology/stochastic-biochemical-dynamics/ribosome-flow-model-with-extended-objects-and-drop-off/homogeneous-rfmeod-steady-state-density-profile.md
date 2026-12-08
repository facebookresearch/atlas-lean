# Homogeneous RFMEOD steady-state density profile

This page concerns the ribosome flow model of extended objects with drop-off (RFMEOD) with equal hopping rates and equal nonzero drop-off rates, and asks how the steady-state reader and coverage densities vary along the chain.

**Model (RFMEOD).** A chain of $n$ sites is traversed left to right by particles of size $\ell$, a particle being located at the site of its leftmost end (its *reader*). Let $x_i(t) \in [0,1]$ be the reader density at site $i$ and $y_i = x_{i-\ell+1} + \dots + x_i$ the coverage density (with $x_j = 0$ for $j \le 0$ and $y_i = 0$ for $i > n$). With hopping rates $\lambda_0,\dots,\lambda_n > 0$ and drop-off rates $\alpha_1,\dots,\alpha_n \ge 0$, set

$$f_0 = \lambda_0(1 - y_\ell), \qquad f_i = \lambda_i x_i(1 - y_{i+\ell}) \;(1 \le i \le n-1), \qquad f_n = \lambda_n x_n, \qquad g_i = \alpha_i x_i,$$

and

$$\dot x_i = f_{i-1}(x) - f_i(x) - g_i(x_i), \qquad i = 1,\dots,n.$$

Let $e = (e_1,\dots,e_n)$ be the steady state of the RFMEOD, the point at which the right-hand sides vanish, $f_{i-1}(e) = f_i(e) + g_i(e_i)$ for $i = 1,\dots,n$; its entries $e_i$ are the steady-state reader densities. Write $y_i$ also for the steady-state coverage density, $y_i = e_{i-\ell+1} + \dots + e_i$.

**Proposition.** For the RFMEOD, if all $\lambda_i = \lambda$ and $\alpha_i = \alpha \ne 0$, then $e_i = \left(\frac{\lambda + \alpha}{\lambda}\right)^{n-i} e_n$ for $i = n-\ell+1,\dots,n$, the reader densities decrease strictly along the chain, $e_1 > e_2 > \dots > e_n$, and $y_\ell > y_{\ell+1} > \dots > y_n$.

## Expansion

The last $\ell - 1$ equations are linear because a particle reading one of the last codons has nothing ahead of it; at steady state $\lambda e_{i-1} = (\lambda + \alpha) e_i$ there, which gives the geometric profile.

## Sources

- A. Jain, A. K. Gupta, "Modeling transport of extended interacting objects with drop-off phenomenon", PLoS ONE 17 (2022) e0267858, Proposition 7, <https://doi.org/10.1371/journal.pone.0267858>, PMCID PMC9060384.
