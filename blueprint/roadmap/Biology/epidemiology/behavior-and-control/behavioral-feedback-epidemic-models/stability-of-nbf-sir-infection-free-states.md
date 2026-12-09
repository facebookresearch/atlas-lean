# Stability of NBF-SIR infection-free states

This page considers the infection-free states of the network behavioral-feedback SIR model, in which the interaction matrix between subpopulations depends on the epidemic state. It asks when such a state is stable or unstable, in terms of a matrix built from the susceptible levels and the interaction matrix.

**Setting.** A population is divided into $n$ subpopulations with susceptible fractions $x_i$ and infected fractions $y_i$ (recovered $1-x_i-y_i$). The state space is $\mathcal S=\{(x,y)\in[0,1]^{2n}:x+y\le\mathbf 1\}$, where $\mathbf 1$ is the all-ones vector and inequalities hold entrywise. In the **network behavioral-feedback SIR (NBF-SIR) model**

$$\dot x_i=-x_i\sum_jA_{ij}(x,y)\,y_j,\qquad \dot y_i=x_i\sum_jA_{ij}(x,y)\,y_j-\gamma y_i,\qquad i=1,\dots,n,$$

with recovery rate $\gamma>0$, the interaction matrix $A:[0,1]^{2n}\to\mathbb R^{n\times n}_{\ge0}$ is a $C^1$ function of the epidemic state. $A_{ij}$ is proportional to the rate at which infected individuals of group $j$ infect susceptibles of group $i$, and its dependence on $(x,y)$ encodes endogenous behaviour such as voluntary distancing when prevalence is high. Let $\mathcal S^*=\{(x,0):x\in[0,1]^n\}$ be the set of infection-free states, where $0$ is the zero vector. Write $[x]=\mathrm{diag}(x)$ for the diagonal matrix with diagonal $x$, and $\lambda_{\max}$ for the spectral abscissa, the largest real part of an eigenvalue.

**Theorem.** An equilibrium $(x,0)\in\mathcal S^*$ is unstable if $\lambda_{\max}([x]A(x,0))>\gamma$ and stable if $\lambda_{\max}([x]A(x,0))<\gamma$.

## Expansion

Infection-free states form a continuum of equilibria. Linearizing in the infected directions gives $\dot y=([x]A(x,0)-\gamma I)y$, whose spectral abscissa decides whether a small reintroduced infection grows. As a result, $\lambda_{\max}([x]A(x,0))/\gamma$ acts as an effective reproduction number at the current susceptible level.

## Sources

- M. Alutto, L. Cianfanelli, G. Como, F. Fagnani, "Network behavioral-feedback SIR epidemic model", *Automatica* 193 (2026), 113220, Theorem 1, <https://doi.org/10.1016/j.automatica.2026.113220> (preprint arXiv:2507.03852).
