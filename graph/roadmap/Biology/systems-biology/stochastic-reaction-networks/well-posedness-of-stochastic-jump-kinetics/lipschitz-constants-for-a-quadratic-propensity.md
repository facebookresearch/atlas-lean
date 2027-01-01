# Lipschitz constants for a quadratic propensity

This page asks which constants a single reaction with a quadratic propensity admits in the one-sided Lipschitz condition on the drift of the reaction-rate equation. The page gives those constants in an explicit form.

**Setting.** A reaction network on $D$ species has $R$ reactions. Reaction $r$ fires at propensity $w_r(x) \ge 0$ in state $x \in \mathbb{Z}_+^D$ and changes the state by $-\mathbb{N}_r$. Here $\mathbb{N} \in \mathbb{Z}^{D \times R}$ is the stoichiometric matrix and $\mathbb{N}_r$ is its $r$-th column. The function $F(x) = -\mathbb{N} w(x)$, with $w = (w_1, \dots, w_R)^{\mathsf T}$, is the drift of the reaction-rate ODE $\dot x = F(x)$. $M$ and $\mu$ are the constants of the one-sided Lipschitz condition $(x - y, F(x) - F(y)) \le (M + \mu\|x+y\|_1)\|x - y\|^2$. In this condition, $(\cdot,\cdot)$ is the Euclidean inner product, $\|\cdot\|$ is the Euclidean norm and $\|x\|_1 = \sum_i |x_i|$. For a single reaction $r$, read the condition with $F$ replaced by the contribution $F_r(x) = -\mathbb{N}_r w_r(x)$ of that reaction. Elementary reactions are inflow, decay and bimolecular reactions, with constant, linear and quadratic propensities.

A quadratic propensity is $w_r(x) = x^{\mathsf T}Sx$ with $S$ a symmetric $D \times D$ matrix. $\|\mathbb{N}_r\|$ is the Euclidean norm of the column $\mathbb{N}_r$, and $\|S\|$ is the spectral norm of $S$ (the matrix norm induced by the Euclidean norm).

**Proposition.** For elementary reactions the constants are explicit: a quadratic propensity $w_r = x^{\mathsf T}Sx$ gives $M = 0$ and $\mu \le \|\mathbb{N}_r\|\,\|S\|$.

## Expansion

Polynomial propensities are not globally Lipschitz. So the assumptions use one-sided bounds, which allow the dissipative nonlinearities typical of bimolecular chemistry.

## Sources

- Stefan Engblom, "On the Stability of Stochastic Jump Kinetics", Applied Mathematics 05 (2014), 3217–3239, <https://doi.org/10.4236/am.2014.519300>; numbering as in arXiv:1202.3892: Proposition 3.6.
