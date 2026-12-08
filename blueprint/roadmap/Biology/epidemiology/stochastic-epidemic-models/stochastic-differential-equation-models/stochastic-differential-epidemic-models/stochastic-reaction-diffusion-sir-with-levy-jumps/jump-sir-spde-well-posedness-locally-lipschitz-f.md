# Jump SIR SPDE well-posedness, locally Lipschitz F

This page is about the stochastic reaction–diffusion SIR model with proportional pure-jump Lévy noise on a bounded domain. Here the incidence rate is only locally Lipschitz but grows at most linearly in the susceptible density. It asks two questions. Does the model have a unique global mild solution for essentially bounded initial data? Does that solution depend continuously on the data?

**Model.** Let $\mathcal{U} \subset \mathbb{R}^n$ ($n \ge 1$) be an open bounded domain with $C^2$ boundary. Impose homogeneous Neumann boundary conditions, so that the outward normal derivatives of $S$, $I$ and $R$ are zero on $\partial\mathcal{U}$. Take nonnegative initial data $S(0,x) = S_0(x)$, $I(0,x) = I_0(x)$ and $R(0,x) = R_0(x)$. Consider

$$
\begin{aligned}
dS &= \bigl[d_1\Delta S + \Lambda(x) - \mu(x) S - F(S, I)\bigr]dt + \int_{\mathbb{Z}} \mathcal{C}_1(z, x)\, S(t-, x)\,\tilde N(dt, dz),\\
dI &= \bigl[d_2\Delta I - (\mu(x) + \gamma(x)) I + F(S, I)\bigr]dt + \int_{\mathbb{Z}} \mathcal{C}_2(z, x)\, I(t-, x)\,\tilde N(dt, dz),\\
dR &= \bigl[d_3\Delta R - \mu(x) R + \gamma(x) I\bigr]dt + \int_{\mathbb{Z}} \mathcal{C}_3(z, x)\, R(t-, x)\,\tilde N(dt, dz).
\end{aligned}
$$

The symbols in this system are as follows.

- $\Delta$ is the Laplacian in $x$, and the diffusion rates are $d_i > 0$.
- $\Lambda, \mu, \gamma$ are positive essentially bounded functions on $\mathcal{U}$.
- $S(t-,x)$, $I(t-,x)$ and $R(t-,x)$ are the left limits in time.
- The noise lives on a filtered probability space $(\Omega, (\mathcal{F}_t)_{t \ge 0}, \mathbb{P})$ that satisfies the usual conditions.
- $\tilde N$ is a compensated Poisson random measure, with $\tilde N((0,t] \times B) = N((0,t] \times B) - t\,\nu(B)$ for $B \in \mathcal{Z}$. Here $N$ is a Poisson random measure, and its intensity $\nu$ is a finite measure on a measurable space $(\mathbb{Z}, \mathcal{Z})$.
- The jump intensities $\mathcal{C}_i(z, x)$ are measurable and essentially bounded in $(z, x)$.

The incidence $F : [0,\infty)^2 \to [0,\infty)$ satisfies
- **(P2)** $F$ is locally Lipschitz, and $F(s, i) \le C_F s$ for a constant $C_F > 0$. An example is Crowley–Martin incidence $\beta(x)\,si/(1 + ai + bsi)$. Here $\beta$ is a positive essentially bounded transmission rate, and $a, b \ge 0$ are constants with $a + b \ne 0$.

**Abstract form.** Write $u = (S, I, R)$. Let $\mathcal{A} = \mathrm{diag}(d_1\Delta, d_2\Delta, d_3\Delta)$, with the Neumann conditions, be the diffusion operator. Let $\mathcal{S}(t)$ be the semigroup that $\mathcal{A}$ generates, which is the Neumann heat semigroup. Set $\mathcal{F}(u) = \bigl(\Lambda - \mu S - F(S, I),\; F(S, I) - (\mu + \gamma) I,\; \gamma I - \mu R\bigr)$ and $\mathcal{G}(z, u) = \bigl(\mathcal{C}_1(z, \cdot) S,\; \mathcal{C}_2(z, \cdot) I,\; \mathcal{C}_3(z, \cdot) R\bigr)$. Then the system reads $du = (\mathcal{A}u + \mathcal{F}(u))\,dt + \int_{\mathbb{Z}} \mathcal{G}(z, u(t-))\,\tilde N(dt, dz)$, with $u(0) = u_0 = (S_0, I_0, R_0)$.

A global mild solution is an $(\mathcal{F}_t)$-adapted càdlàg process $u$, that is, a process that is right-continuous with left limits. It must satisfy the formula in the theorem almost surely for all $t \in [0, T]$, for every $T > 0$. The solution is pathwise unique if every other mild solution $v$ satisfies $\mathbb{P}(u(t) = v(t) \text{ for all } t \in [0, T]) = 1$.

Let $\hat u$ be the mild solution with initial datum $\hat u_0$. Continuous dependence on $u_0$ means that $\sup_{0 \le t \le T} \mathbb{E}\|u(t) - \hat u(t)\|_{L^\infty(\mathcal{U})^3}^2 \to 0$ for every $T > 0$, when $\|u_0 - \hat u_0\|_{L^\infty(\mathcal{U})^3} \to 0$.

**Theorem.** Assume (P2). Then for every $u_0 \in L^\infty(\mathcal{U})^3$, the system has a pathwise unique global càdlàg mild solution $u(t) = \mathcal{S}(t)u_0 + \int_0^t \mathcal{S}(t-s)\mathcal{F}(u(s))\,ds + \int_0^t\!\int_{\mathbb{Z}} \mathcal{S}(t-s)\mathcal{G}(z, u(s-))\,\tilde N(ds, dz)$, depending continuously on $u_0$; here $\mathcal{S}$ is the Neumann heat semigroup.

## Proof sketch

Write the system as an abstract evolution equation $du = (\mathcal{A}u + \mathcal{F}(u))dt + \int \mathcal{G}(z, u)\,\tilde N$. First truncate $F$. For the truncated problem, a Banach fixed-point argument gives a solution. The argument uses an exponentially weighted norm $e^{-\lambda t}$, and if $\lambda$ is large the map is a contraction. For the locally Lipschitz class, the bound $F \le C_F s$ keeps $S$ bounded in $L^\infty$, and this removes the truncation.

## Related topics

- [Kermack–McKendrick SIR model](../../../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/README.md)

## Sources

- Mohamed Mehdaoui, "Well-posedness results for a new class of stochastic spatio-temporal SIR-type models driven by proportional pure-jump Lévy noise", *Applied Mathematical Modelling* 126 (2024), 543–567, <https://doi.org/10.1016/j.apm.2023.11.017>. Preprint version: arXiv:2303.18239 (2023), Theorem 3.2, <https://doi.org/10.48550/arXiv.2303.18239>.
