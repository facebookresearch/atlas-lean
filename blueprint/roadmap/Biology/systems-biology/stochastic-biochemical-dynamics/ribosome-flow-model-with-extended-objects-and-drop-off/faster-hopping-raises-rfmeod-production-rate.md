# Faster hopping raises RFMEOD production rate

This page concerns the ribosome flow model of extended objects with drop-off (RFMEOD), a model of mRNA translation, and asks how the steady-state protein production rate responds when one hopping rate, including the initiation rate, is changed.

**Model (RFMEOD).** A chain of $n$ sites is traversed left to right by particles of size $\ell$, a particle being located at the site of its leftmost end (its *reader*). Let $x_i(t) \in [0,1]$ be the reader density at site $i$ and $y_i = x_{i-\ell+1} + \dots + x_i$ the coverage density (with $x_j = 0$ for $j \le 0$ and $y_i = 0$ for $i > n$). With hopping rates $\lambda_0,\dots,\lambda_n > 0$ and drop-off rates $\alpha_1,\dots,\alpha_n \ge 0$, set

$$f_0 = \lambda_0(1 - y_\ell), \qquad f_i = \lambda_i x_i(1 - y_{i+\ell}) \;(1 \le i \le n-1), \qquad f_n = \lambda_n x_n, \qquad g_i = \alpha_i x_i,$$

and

$$\dot x_i = f_{i-1}(x) - f_i(x) - g_i(x_i), \qquad i = 1,\dots,n.$$

The protein production (output) rate is $R(t) = (\lambda_n + \alpha_n)\,x_n(t)$. Let $e = (e_1,\dots,e_n)$ be the steady state of the RFMEOD, the point at which the right-hand sides vanish, $f_{i-1}(e) = f_i(e) + g_i(e_i)$ for $i = 1,\dots,n$, and let $R = (\lambda_n + \alpha_n) e_n$ be the steady-state output rate, viewed as a function of the rates $\lambda_0,\dots,\lambda_n$ and $\alpha_1,\dots,\alpha_n$.

**Proposition.** For the RFMEOD, $\partial R/\partial \lambda_i > 0$ for $i = 0,\dots,n$: speeding up any step, including initiation $\lambda_0$, raises production.

## Expansion

Monotonicity of $R$ is proved by contradiction: comparing two steady states differing in one rate, the flow balance $f_{i-1}(e) = f_i(e) + g_i(e_i)$ propagates an assumed inequality on $e_n$ backwards along the chain and ends in a contradiction with the inflow equation at site $1$.

## Sources

- A. Jain, A. K. Gupta, "Modeling transport of extended interacting objects with drop-off phenomenon", PLoS ONE 17 (2022) e0267858, Proposition 6, <https://doi.org/10.1371/journal.pone.0267858>, PMCID PMC9060384.
