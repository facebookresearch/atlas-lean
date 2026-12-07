# Trace-maximal quadratic potential is orthogonal

This page concerns linear drift and a quadratic potential. It asks which quadratic potential the trace-maximization program under a linear matrix inequality returns, and whether that potential splits the drift orthogonally into a gradient part and a remainder.

**Setting.** For a drift $f : \mathbb{R}^n \to \mathbb{R}^n$, write $f = -\nabla U + f_U$, where $U : \mathbb{R}^n \to \mathbb{R}$ is a differentiable potential and $f_U$ is the remaining part of the drift. The decomposition is **orthogonal** if $\nabla U\cdot f_U = 0$ everywhere. Here $f(x) = Ax$ for $x \in \mathbb{R}^n$, where $A$ is a full-rank real $n \times n$ matrix that is **stable** (all its eigenvalues have negative real part), and $U(x) = \tfrac12x^\top Px$ with $P = P^\top$ a real $n \times n$ matrix, so that $\nabla U(x) = Px$ and $f_U(x) = (A + P)x$. $\mathrm{tr}(P)$ is the trace of $P$, and $M \preceq 0$ means $x^\top Mx \le 0$ for all $x \in \mathbb{R}^n$.

**Lemma (linear systems).** Let $f(x) = Ax$ with $A$ stable and $U(x) = \tfrac12x^\top Px$, $P = P^\top$. If $P$ maximizes $\mathrm{tr}(P)$ subject to the linear matrix inequality $P(A + P) \preceq 0$, then

$$PA + A^\top P + 2P^2 = 0,$$

i.e. $\nabla U\cdot f_U = 0$: the optimization returns the exact orthogonal decomposition.

## Proof sketch

In the linear case the stationary covariance $\Sigma$ of $dx = Ax\,dt + \sigma I_n\,dW_t$ (with $\sigma > 0$ a constant, $I_n$ the $n \times n$ identity matrix and $W_t$ an $n$-dimensional Wiener process) solves the Lyapunov equation $A\Sigma + \Sigma A^\top + \sigma^2I = 0$, and the orthogonal $P$ is a scaled $\Sigma^{-1}$; the maximal solution of the Riccati equation (Gohberg–Lancaster–Rodman) shows that the trace-maximizing feasible $P$ attains it.

## Sources

- R. D. Brackston, A. Wynn and M. P. H. Stumpf, "Construction of quasipotentials for stochastic dynamical systems: An optimization approach", *Physical Review E* 98 (2018), 022136, <https://doi.org/10.1103/physreve.98.022136>. Preprint version: arXiv:1805.07273 (2018), Lemma 1 (Appendix A), <https://doi.org/10.48550/arXiv.1805.07273>.
