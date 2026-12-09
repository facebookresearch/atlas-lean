# Delayed quasispecies: periodic solution bounds

This page asks where any periodic solution of the two-class quasispecies model can lie, depending on how the probability of faithful master replication compares with the backward mutation probability. The model has replication time lags, periodic replication rates and mutation in both directions.

**Model.** A population of replicators is split into the master sequence (fraction $x_0$) and a pool of mutants ($x_1$), both functions of time $t$. Replication takes time, introducing lags $r_0, r_1 \ge 0$, and replication rates $f_0(t), f_1(t)$ are positive continuous $T$-periodic functions, with period $T$ (for example seasonal or therapy-driven forcing). With forward mutation probability $\mu \in [0,1]$ (master to mutant) and backward probability $\xi \in [0,1]$ (mutant to master), and the constant-population dilution $\Phi(t) = f_0(t)x_0(t - r_0) + f_1(t)x_1(t - r_1)$,

$$\dot x_0 = f_0(1-\mu)\,x_0(t - r_0) + f_1\,\xi\,x_1(t - r_1) - x_0(t)\,\Phi(t),$$

$$\dot x_1 = f_0\,\mu\,x_0(t - r_0) + f_1(1 - \xi)\,x_1(t - r_1) - x_1(t)\,\Phi(t).$$

The simplex is $\Sigma = \{x_0 + x_1 = 1,\ x_0, x_1 > 0\}$.

**Theorem.** Assume $\mu, \xi \in (0,1)$ (both mutation directions present, neither certain). Every positive $T$-periodic solution in $(0,1)^2$ lies in $\Sigma$ and: if $1 - \mu > \xi$, then $\xi < x_0(t) < 1 - \mu$ and $\mu < x_1(t) < 1 - \xi$ for all $t$; if $1 - \mu < \xi$, then $1 - \mu < x_0(t) < \xi$ and $1 - \xi < x_1(t) < \mu$ for all $t$; if $1 - \mu = \xi$, the solution is constant, $x_0 \equiv \xi$, $x_1 \equiv 1 - \xi$.

## Expansion

On the invariant simplex the system reduces to a single scalar delay equation for $x_0$, with $\dot x_0 = \Phi(t)\big(w(t) - x_0(t)\big)$ where $w = \big(f_0(1-\mu)x_0(t-r_0) + f_1\xi x_1(t-r_1)\big)/\Phi$ is a weighted average of $1 - \mu$ and $\xi$, so $x_0$ is always driven toward the interval between them. The strict bounds follow from comparison at points where $x_0$ attains its extrema. When $1 - \mu = \xi$, master and mutant pools produce masters at the same rate, so the composition is frozen at $\xi$ regardless of lags and forcing.

## Sources

- Edward A. Turner, Francisco Crespo, Josep Sardanyés and Nolbert Morales, "Quasispecies dynamics with time lags and periodic fluctuations in replication", *Journal of Mathematical Biology* 91 (2025), 13, <https://doi.org/10.1007/s00285-025-02239-4>. Numbering as in the preprint arXiv:2412.10475v1, <https://arxiv.org/abs/2412.10475v1>: Theorem 3 (Section 3.2, periodic fitness with backward mutation).
