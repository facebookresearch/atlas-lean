# Global stability of the SIS patch endemic equilibrium with equal migration rates

**Setting.** Consider the deterministic SIS patch model on finitely many patches $j = 1,\dots,\ell$, $\ell \ge 1$, with a common migration rate $\nu > 0$ for susceptible and infectious individuals ([vector field](field.md)):

$$\frac{ds_j}{dt} = -\lambda_j\frac{s_j i_j}{s_j+i_j} + \gamma_j i_j + \nu\sum_{k\neq j}\big(a_{kj}s_k - a_{jk}s_j\big),\qquad \frac{di_j}{dt} = \lambda_j\frac{s_j i_j}{s_j+i_j} - \gamma_j i_j + \nu\sum_{k\neq j}\big(a_{kj}i_k - a_{jk}i_j\big),$$

with $\lambda_j, \gamma_j > 0$ and an irreducible, symmetric connectivity matrix $A = (a_{ij})$; at an empty patch, $s_j = i_j = 0$, the incidence term is read as $0$, its continuous extension on nonnegative states. The [feasible states](feasible.md) are the nonnegative states with total population $\sum_j (s_j + i_j) = 1$, and a [solution](is-solution.md) is a forward trajectory on $[0, \infty)$ that stays feasible. Let $\Lambda = \operatorname{diag}(\lambda_j)$, $\Gamma = \operatorname{diag}(\gamma_j)$, and let $D$ be the [migration matrix](migration-matrix.md), with $d_{ij} = a_{ij}$ for $i \ne j$ and $d_{ii} = -\sum_{k\ne i} a_{ik}$. With $V = \nu D - \Gamma$, the [basic reproduction number](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md) is

$$\mathcal{R}_0 = \rho(-\Lambda V^{-1}).$$

**Theorem.** Assume $\mathcal{R}_0 > 1$. Then:

1. there is an endemic equilibrium $z^* = (s_1^*, i_1^*, \dots, s_\ell^*, i_\ell^*)$: a feasible state with every $i_j^* > 0$ at which the vector field vanishes; it is the only feasible equilibrium whose infectious part is not zero;
2. for every feasible initial state with a nonzero infectious part there is a solution starting from it;
3. $z^*$ is Lyapunov stable relative to the solutions whose initial infectious part is nonzero, and every such solution converges to $z^*$.

## Sources

- T. Yeo, "Stochastic and deterministic SIS patch model", arXiv:2007.07583 (2020), Proposition 3.1, Lemmas 3.1–3.3 and Theorem 3.3, <https://doi.org/10.48550/arXiv.2007.07583>.
- L. J. S. Allen, B. M. Bolker, Y. Lou and A. L. Nevai, "Asymptotic profiles of the steady states for an SIS epidemic patch model", SIAM J. Appl. Math. 67 (2007).
