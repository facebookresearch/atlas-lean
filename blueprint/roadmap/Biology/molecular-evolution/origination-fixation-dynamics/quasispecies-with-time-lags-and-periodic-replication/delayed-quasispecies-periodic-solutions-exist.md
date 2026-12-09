# Delayed quasispecies: periodic solutions exist

This page asks whether the two-class quasispecies model has a periodic solution in the simplex of population fractions, and where in the simplex such a solution lies. The model has replication time lags, periodically varying replication rates and mutation in both directions.

**Model.** A population of replicators is split into the master sequence (fraction $x_0$) and a pool of mutants ($x_1$), both functions of time $t$. Replication takes time, introducing lags $r_0, r_1 \ge 0$, and replication rates $f_0(t), f_1(t)$ are positive continuous $T$-periodic functions, with period $T$ (for example seasonal or therapy-driven forcing). With forward mutation probability $\mu \in [0,1]$ (master to mutant) and backward probability $\xi \in [0,1]$ (mutant to master), and the constant-population dilution $\Phi(t) = f_0(t)x_0(t - r_0) + f_1(t)x_1(t - r_1)$,

$$\dot x_0 = f_0(1-\mu)\,x_0(t - r_0) + f_1\,\xi\,x_1(t - r_1) - x_0(t)\,\Phi(t),$$

$$\dot x_1 = f_0\,\mu\,x_0(t - r_0) + f_1(1 - \xi)\,x_1(t - r_1) - x_1(t)\,\Phi(t).$$

The simplex is $\Sigma = \{x_0 + x_1 = 1,\ x_0, x_1 > 0\}$.

**Theorem.** Assume $\mu, \xi \in (0,1)$ (both mutation directions present, neither certain). If $\xi \ne 1 - \mu$, the delayed system has at least one positive $T$-periodic solution in $\Sigma$, and it satisfies

$$\min\{1-\mu, \xi\} \le x_0(t) \le \max\{1-\mu, \xi\}, \qquad \min\{1-\xi, \mu\} \le x_1(t) \le \max\{1-\xi, \mu\}.$$

## Expansion

On the invariant simplex the system reduces to a single scalar delay equation for $x_0$. The interval $[\min\{1-\mu,\xi\}, \max\{1-\mu,\xi\}]$ is forward invariant for the reduced equation, since $\dot x_0 = \Phi(t)\big(w(t) - x_0(t)\big)$ where $w = \big(f_0(1-\mu)x_0(t-r_0) + f_1\xi x_1(t-r_1)\big)/\Phi$ is a weighted average of $1 - \mu$ and $\xi$, so $x_0$ is always driven toward that interval. The paper rewrites the periodic boundary-value problem as a fixed-point problem for a completely continuous operator and applies Leray–Schauder degree on a box given by these bounds to obtain a periodic orbit.

## Sources

- Edward A. Turner, Francisco Crespo, Josep Sardanyés and Nolbert Morales, "Quasispecies dynamics with time lags and periodic fluctuations in replication", *Journal of Mathematical Biology* 91 (2025), 13, <https://doi.org/10.1007/s00285-025-02239-4>. Numbering as in the preprint arXiv:2412.10475v1, <https://arxiv.org/abs/2412.10475v1>: Theorem 2 (Section 3.2, periodic fitness with backward mutation).
