# Basic properties of the NBF-SIR model

This page covers the network behavioral-feedback SIR model, where infection rates between subpopulations depend on the current epidemic state. It asks whether the model is well posed, how the susceptible and infected fractions behave over time, what its equilibria are, and where its solutions end up.

**Setting.** A population is divided into $n$ subpopulations with susceptible fractions $x_i$ and infected fractions $y_i$ (recovered $1-x_i-y_i$). The state space is $\mathcal S=\{(x,y)\in[0,1]^{2n}:x+y\le\mathbf 1\}$, where $\mathbf 1$ is the all-ones vector and inequalities between vectors hold entrywise. In the **network behavioral-feedback SIR (NBF-SIR) model**

$$\dot x_i=-x_i\sum_jA_{ij}(x,y)\,y_j,\qquad \dot y_i=x_i\sum_jA_{ij}(x,y)\,y_j-\gamma y_i,\qquad i=1,\dots,n,$$

with recovery rate $\gamma>0$, the interaction matrix $A:[0,1]^{2n}\to\mathbb R^{n\times n}_{\ge0}$ is a $C^1$ function of the epidemic state. $A_{ij}$ is proportional to the rate at which infected individuals of group $j$ infect susceptibles of group $i$, and its dependence on $(x,y)$ encodes endogenous behaviour such as voluntary distancing when prevalence is high. Here $x(t)=(x_i(t))$ and $y(t)=(y_i(t))$ are the state vectors at time $t$, $x(0)$ is the initial susceptible vector, and $0$ is the zero vector. A state $(x,0)$ with no infected individuals is called infection-free.

**Proposition.** Solutions exist, are unique and stay in $\mathcal S$; each $x_i(t)$ is non-increasing; positivity of $x_i$ and of $y_i$ is preserved; the equilibria are exactly the infection-free states $\mathcal S^*=\{(x,0):x\in[0,1]^n\}$; and every solution converges to some $(x^*,0)$ with $0\le x^*\le x(0)$.

## Expansion

Infection-free states form a continuum of equilibria. Monotone decrease of $x$ forces convergence to the equilibrium set.

## Sources

- M. Alutto, L. Cianfanelli, G. Como, F. Fagnani, "Network behavioral-feedback SIR epidemic model", *Automatica* 193 (2026), 113220, Proposition 1, <https://doi.org/10.1016/j.automatica.2026.113220> (preprint arXiv:2507.03852).
