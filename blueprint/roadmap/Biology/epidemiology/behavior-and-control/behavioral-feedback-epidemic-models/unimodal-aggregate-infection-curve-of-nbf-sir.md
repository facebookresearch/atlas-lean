# Unimodal aggregate infection curve of NBF-SIR

This page studies the transient dynamics of the network behavioral-feedback SIR model when the interaction matrix factors into a susceptibility term and an infectivity term, each depending on the state locally. It asks how many peaks a weighted aggregate of the infected fractions can have over time.

**Setting.** A population is divided into $n$ subpopulations with susceptible fractions $x_i$ and infected fractions $y_i$ (recovered $1-x_i-y_i$). The state space is $\mathcal S=\{(x,y)\in[0,1]^{2n}:x+y\le\mathbf 1\}$, where $\mathbf 1$ is the all-ones vector and inequalities hold entrywise. The recovery rate is $\gamma>0$. The network behavioral-feedback SIR model is considered for interaction matrices of the form $A_{ij}(x,y)=g_i(x_i)f_j(y_j)$, with functions $g_i,f_j:[0,1]\to[0,\infty)$, i.e.

$$\dot x_i=-x_ig_i(x_i)\sum_jf_j(y_j)y_j,\qquad \dot y_i=x_ig_i(x_i)\sum_jf_j(y_j)y_j-\gamma y_i,\qquad i=1,\dots,n.$$

Here $g,f>0$ means that every $g_i$ and every $f_j$ takes positive values. "Nonzero initial $x(0),y(0)$" means that the initial state $(x(0),y(0))$ lies in $\mathcal S$ and that each of the vectors $x(0)$ and $y(0)$ has at least one positive entry. A dot denotes the time derivative, so $\dot{\bar y}(0)$ is the derivative of $\bar y$ at $t=0$.

**Theorem.** With $g,f>0$, $x_ig_i(x_i)$ increasing and $f_j(y_j)y_j$ increasing and concave, and nonzero initial $x(0),y(0)$, the aggregate infection curve $\bar y(t)=\sum_jf_j(y_j(t))y_j(t)$ is either strictly decreasing for all $t\ge0$ (if $\dot{\bar y}(0)\le0$) or strictly increasing up to a single peak time $\hat t$ and strictly decreasing afterwards (if $\dot{\bar y}(0)>0$).

## Expansion

Unimodality uses the rank-one-like structure: the force of infection is a common scalar $\bar y$ weighted by group susceptibilities. The increasing-and-concave assumption on $f_jy_j$ (behavioural response weakening the growth of infection pressure) ensures that once $\bar y$ starts to decline it cannot rise again. This extends the single-peak property of homogeneous SIR epidemics to heterogeneous populations with behavioural feedback.

## Sources

- M. Alutto, L. Cianfanelli, G. Como, F. Fagnani, "Network behavioral-feedback SIR epidemic model", *Automatica* 193 (2026), 113220, Theorem 2, <https://doi.org/10.1016/j.automatica.2026.113220> (preprint arXiv:2507.03852).
