# Semidefinite infeasibility certificates for steady states of uncertain reaction networks

**Problem.** A biochemical reaction network with mass-action kinetics is

$$\dot x = S\,v(x, p), \qquad v_j(x, p) = p_j\prod_{k=1}^n x_k^{\sigma_{jk}}, \quad j = 1, \dots, m,$$

with concentrations $x \in \mathbb{R}^n$, stoichiometric matrix $S \in \mathbb{R}^{n\times m}$, rate constants $p$ and integer reactant coefficients $\sigma_{jk}$. Given a box $\mathcal{P}$ of admissible parameters, the goal is an outer bound on the set of all steady states $\{x : Sv(x,p) = 0 \text{ for some } p \in \mathcal{P}\}$ (global sensitivity analysis of steady states). For a candidate box $\mathcal{X}$ in state space, the feasibility problem (P) asks for $x \in \mathcal{X}$, $p \in \mathcal{P}$ with $Sv(x,p) = 0$.

**Relaxation.** Collect a vector $\xi \in \mathbb R^k$ of monomials in $(x, p)$, with first entry $1$, such that each steady-state equation is a quadratic form in $\xi$ and each box constraint is linear in $\xi$: $Sv(x,p) = 0$ becomes $\xi^\top Q_i\xi = 0$ ($i = 1, \dots, n$, with $Q_i$ symmetric) and the bounds, including the induced bounds on products such as $p_jx_i$, become $B\xi \ge 0$ componentwise for a matrix $B \in \mathbb R^{(2k-2)\times k}$. Setting $X = \xi\xi^\top$ and dropping $\mathrm{rank}\,X = 1$ gives the semidefinite feasibility problem (RP): find symmetric $X \succeq 0$ with $X_{11} = 1$, $\mathrm{tr}(Q_iX) = 0$ for all $i$, and $BXe_1 \ge 0$, $BXB^\top \ge 0$ componentwise, where $e_1 = (1, 0, \dots, 0)^\top$. If (P) is feasible, so is (RP).

**Theorem.** Let (D) be the semidefinite program (the source's dual (9))

$$\max\ \nu_{n+1}\quad\text{subject to}\quad B^\top\lambda_2B+e_1\lambda_1^\top B+B^\top\lambda_1e_1^\top+\lambda_3+\sum_{i=1}^n\nu_iQ_i+\nu_{n+1}e_1e_1^\top=0,\qquad \lambda_1\ge0,\ \lambda_2\ge0,\ \lambda_3\succeq0,$$

over $\lambda_1 \in \mathbb R^{2k-2}$ and symmetric $\lambda_2$ of size $2k-2$, both componentwise non-negative (box constraints), symmetric $\lambda_3$ of size $k$ (semidefiniteness) and $\nu \in \mathbb R^{n+1}$ (equalities, with $\nu_{n+1}$ attached to $X_{11} = 1$). If (D) has a feasible point with $\nu_{n+1} > 0$, then (RP) and hence (P) are infeasible: the box $\mathcal{X}$ contains no steady state for any parameter in $\mathcal{P}$. (D) is the Lagrange dual of (RP) after the change of variables $\nu \mapsto -\nu$, $\lambda_1 \mapsto 2\lambda_1$. The sign matters: in the source's Lagrangian $\nu_{n+1}$ enters as $+\nu_{n+1}(X_{11} - 1)$, so that dual's objective is $-\nu_{n+1}$, and its constraint is met with $\nu_{n+1} > 0$ for every box by $\lambda_3 = \nu_{n+1}e_1e_1^\top$ with all other multipliers zero.

## Proof sketch

Directly: if $X$ is feasible for (RP), taking the trace of the equality in (D) against $X$ gives $\mathrm{tr}(\lambda_2BXB^\top) + 2\lambda_1^\top BXe_1 + \mathrm{tr}(\lambda_3X) + \nu_{n+1} = 0$, and the first three terms are non-negative, so $\nu_{n+1} \le 0$. In the source's argument, the dual constraints are homogeneous, so the dual optimal value is either $0$ or $+\infty$, and a feasible point with $\nu_{n+1} > 0$ can be scaled to make the dual objective arbitrarily large. Weak duality for semidefinite programs gives $d^* \le p^*$, where $p^* = 0$ if the relaxation is feasible and $+\infty$ otherwise, so $d^* = \infty$ forces infeasibility. A dual feasible point is thus a numerical certificate, checkable independently of the solver, that a region of state space is free of steady states. Bisecting the state-space box and discarding certified-infeasible pieces yields guaranteed outer approximations of the steady-state region; applied to a conversion reaction and an enzymatic cycle, this bounds how far steady states can move under given parameter uncertainty.

## Sources

- Steffen Waldherr, Rolf Findeisen and Frank Allgöwer, "Global Sensitivity Analysis of Biochemical Reaction Networks via Semidefinite Programming", *IFAC Proceedings Volumes* 41 (2008), 9701–9706, <https://doi.org/10.3182/20080706-5-kr-1001.01641>. Preprint version: arXiv:0904.4592 (2009), problem statement (Section 2), semidefinite relaxation (Section 3.1), Theorem 1 (Section 3.2), and the bounding algorithm (Section 4), <https://doi.org/10.48550/arXiv.0904.4592>.
