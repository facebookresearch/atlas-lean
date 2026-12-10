# Lipschitz constant M for linear propensities

This page asks which constant a reaction network with linear propensities admits in the one-sided Lipschitz condition on the drift of its reaction-rate equation. The page gives that constant in an explicit form.

**Setting.** A reaction network on $D$ species has $R$ reactions. Reaction $r$ fires at propensity $w_r(x) \ge 0$ in state $x \in \mathbb{Z}_+^D$ and changes the state by $-\mathbb{N}_r$. Here $\mathbb{N} \in \mathbb{Z}^{D \times R}$ is the stoichiometric matrix and $\mathbb{N}_r$ is its $r$-th column. The function $F(x) = -\mathbb{N} w(x)$, with $w = (w_1, \dots, w_R)^{\mathsf T}$, is the drift of the reaction-rate ODE $\dot x = F(x)$. $M$ is the constant of the one-sided Lipschitz condition $(x - y, F(x) - F(y)) \le (M + \mu\|x+y\|_1)\|x - y\|^2$. In this condition, $(\cdot,\cdot)$ is the Euclidean inner product, $\|\cdot\|$ is the Euclidean norm and $\|x\|_1 = \sum_i |x_i|$. Elementary reactions are inflow, decay and bimolecular reactions, with constant, linear and quadratic propensities.

Linear propensities are $w_r(x) = q_r^{\mathsf T}x$ with vectors $q_r \in \mathbb{R}^D$, and $Q$ is the $D \times R$ matrix with columns $q_r$. The Euclidean logarithmic norm of a square matrix $G$ is the largest eigenvalue of $(G + G^{\mathsf T})/2$, that is, the smallest $m$ with $(v, Gv) \le m\|v\|^2$ for all vectors $v$.

**Proposition.** For elementary reactions the constants are explicit: linear propensities $w_r = q_r^{\mathsf T}x$ give $M$ equal to the Euclidean logarithmic norm of $-\mathbb{N}Q^{\mathsf T}$.

## Sources

- Stefan Engblom, "On the Stability of Stochastic Jump Kinetics", Applied Mathematics 05 (2014), 3217–3239, <https://doi.org/10.4236/am.2014.519300>; numbering as in arXiv:1202.3892: Proposition 3.5.
