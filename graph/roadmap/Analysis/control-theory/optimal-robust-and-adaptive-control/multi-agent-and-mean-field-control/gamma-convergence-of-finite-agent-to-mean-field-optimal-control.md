# Γ-convergence of finite leader–follower sparse optimal control to its mean-field limit

Fornasier–Piccoli–Rossi prove that the costs of the leader–follower sparse optimal control problems with $N$ followers $\Gamma$-converge, for the weak $L^1$ topology on controls, to the cost of the mean-field problem, so that the mean-field problem has optimal controls obtained as weak limits of finite-$N$ optimal controls.

Use the setting of the page [Mean-field sparse optimal control problem for leaders and followers](mean-field-sparse-optimal-control-problem.md): $d, m \ge 1$, $T > 0$, a compact control set $U \subset \mathbb{R}^{d \times m}$, an interaction kernel $H$ satisfying (H), a running cost $L$ satisfying (L), the space $\mathcal{X}$ with the metric (3.5), the finite system (1.9) and the mean-field system (3.4). Fix $(y^0, w^0, \mu^0) \in \mathcal{X}$ and atomic measures $\mu_N^0 = \frac{1}{N} \sum_{i=1}^N \delta_{(x_i^0, v_i^0)}$ with $\operatorname{supp}(\mu^0) \cup \operatorname{supp}(\mu_N^0) \subset B(0, R)$ for all $N$ and $W_1(\mu_N^0, \mu^0) \to 0$. On $\mathcal{U} = L^1([0, T], U)$ with the weak $L^1$ topology define

$$
F(u) = \int_0^T \Bigl( L\bigl(y(t), w(t), \mu(t)\bigr) + \frac{1}{m} \sum_{k=1}^m |u_k(t)| \Bigr) dt, \qquad F_N(u) = \int_0^T \Bigl( L\bigl(y_N(t), w_N(t), \mu_N(t)\bigr) + \frac{1}{m} \sum_{k=1}^m |u_k(t)| \Bigr) dt,
$$

where $(y, w, \mu)$ is the unique solution of (3.4) with initial data $(y^0, w^0, \mu^0)$ and control $u$, and $(y_N, w_N, x_N, v_N)$ is the Carathéodory solution of (1.9) with initial data $(y^0, w^0, x_N^0, v_N^0)$ and control $u$, with $\mu_N(t) = \frac{1}{N} \sum_{i=1}^N \delta_{(x_{i,N}(t), v_{i,N}(t))}$. Following Definition 5.1, $F_N$ **$\Gamma$-converges** to $F$ if (1) $F(u) \le \liminf_N F_N(u_N)$ for every $u$ and every sequence $u_N \to u$, and (2) every $u$ has a sequence $u_N \to u$ with $F(u) \ge \limsup_N F_N(u_N)$.

**Theorem (Fornasier–Piccoli–Rossi, Theorem 5.3 and Corollary 5.4).**

1. (**$\Gamma$-convergence; Theorem 5.3.**) The functionals $(F_N)_{N \in \mathbb{N}}$ on $\mathcal{U}$ $\Gamma$-converge to $F$.
2. (**Existence and approximation of optimal controls; Corollary 5.4.**) The mean-field optimal control problem $\min_{u \in \mathcal{U}} F(u)$, problem (5.8), has solutions, and solutions of it can be constructed as weak limits $u^*$ of sequences of optimal controls $u_N^*$ of the finite-dimensional problems $\min_{u \in \mathcal{U}} F_N(u)$.

## Remarks

The source's claims beyond the statement above. Remark 5.2 (Section 5): "Observe that the choice of the functionals $F_N$ depends on the choice of the sequence $\mu_N^0$ approximating $\mu^0$."

## Depends on

- [Mean-field sparse optimal control problem for leaders and followers](mean-field-sparse-optimal-control-problem.md): the systems (1.9) and (3.4), hypotheses (H) and (L), and problem (5.8).
- [Wasserstein distance of order $p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md): the convergence $W_1(\mu_N^0, \mu^0) \to 0$.

## Proof depends on

- [Mean-field sparse optimal control problem for leaders and followers](mean-field-sparse-optimal-control-problem.md): the convergence of finite trajectories to solutions of (3.4) (Theorem 3.3) and their uniqueness (Proposition 3.2).

## Sources

- [M. Fornasier, B. Piccoli, and F. Rossi, Mean-field sparse optimal control, *Philos. Trans. R. Soc. A* 372 (2014), 20130400](https://doi.org/10.1098/rsta.2013.0400), Section 5, Definition 5.1, functionals (5.1) and (5.3), Remark 5.2, Theorem 5.3 and Corollary 5.4.
