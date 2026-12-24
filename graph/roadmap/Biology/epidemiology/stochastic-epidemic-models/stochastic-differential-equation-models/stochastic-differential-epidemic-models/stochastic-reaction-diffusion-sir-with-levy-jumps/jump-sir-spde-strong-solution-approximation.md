# Jump SIR SPDE: strong-solution approximation

This page is about how the mild solution of the stochastic reaction–diffusion SIR model with Lévy jumps relates to strong solutions. It asks whether strong solutions of problems smoothed by the resolvent of the diffusion operator approximate the mild solution.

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

The incidence $F : [0,\infty)^2 \to [0,\infty)$ is in one of two classes.
- **(P1)** $F$ is globally Lipschitz: there is $L_F > 0$ with $|F(s_1, i_1) - F(s_2, i_2)| \le L_F\bigl(|s_1 - s_2|^2 + |i_1 - i_2|^2\bigr)^{1/2}$.
- **(P2)** $F$ is locally Lipschitz, and $F(s, i) \le C_F s$ for a constant $C_F > 0$.

**Abstract form.** Write $u = (S, I, R)$. Let $\mathcal{A} = \mathrm{diag}(d_1\Delta, d_2\Delta, d_3\Delta)$, with the Neumann conditions, be the diffusion operator. Its domain is $\mathcal{D}(\mathcal{A})$. Let $\mathcal{S}(t)$ be the semigroup that $\mathcal{A}$ generates, which is the Neumann heat semigroup. Set $\mathcal{F}(u) = \bigl(\Lambda - \mu S - F(S, I),\; F(S, I) - (\mu + \gamma) I,\; \gamma I - \mu R\bigr)$ and $\mathcal{G}(z, u) = \bigl(\mathcal{C}_1(z, \cdot) S,\; \mathcal{C}_2(z, \cdot) I,\; \mathcal{C}_3(z, \cdot) R\bigr)$. Then the system reads $du = (\mathcal{A}u + \mathcal{F}(u))\,dt + \int_{\mathbb{Z}} \mathcal{G}(z, u(t-))\,\tilde N(dt, dz)$, with $u(0) = u_0 = (S_0, I_0, R_0)$.

The mild solution $u$ is the pathwise unique global càdlàg process with $u(t) = \mathcal{S}(t)u_0 + \int_0^t \mathcal{S}(t-s)\mathcal{F}(u(s))\,ds + \int_0^t\!\int_{\mathbb{Z}} \mathcal{S}(t-s)\mathcal{G}(z, u(s-))\,\tilde N(ds, dz)$. Under (P1), [Jump SIR SPDE well-posedness, Lipschitz incidence](jump-sir-spde-well-posedness-lipschitz-incidence.md) gives it. Under (P2), [Jump SIR SPDE well-posedness, locally Lipschitz F](jump-sir-spde-well-posedness-locally-lipschitz-f.md) gives it.

**Regularized problems.** For $\theta > 0$, the resolvent of the diffusion operator is $\mathcal{R}(\theta) = (\theta - \mathcal{A})^{-1} = \int_0^\infty e^{-\theta t}\mathcal{S}(t)\,dt$. The problem regularized by $\theta\mathcal{R}(\theta)$ is

$$du^\theta = \bigl(\mathcal{A}u^\theta + \theta\mathcal{R}(\theta)\mathcal{F}(u^\theta)\bigr)\,dt + \int_{\mathbb{Z}} \mathcal{G}(z, u^\theta(t-))\,\tilde N(dt, dz), \qquad u^\theta(0) = \theta\mathcal{R}(\theta)u_0.$$

A strong solution of this problem is an adapted càdlàg process $u^\theta$ with values in $\mathcal{D}(\mathcal{A})$. It must satisfy the following almost surely for all $t \in [0, T]$:

$$u^\theta(t) = u^\theta(0) + \int_0^t \mathcal{A}u^\theta(s)\,ds + \int_0^t \theta\mathcal{R}(\theta)\mathcal{F}(u^\theta(s))\,ds + \int_0^t\!\int_{\mathbb{Z}} \mathcal{G}(z, u^\theta(s-))\,\tilde N(ds, dz).$$

The mean-square limit, uniformly on $[0,T]$, means that $\sup_{0 \le t \le T} \mathbb{E}\|u^\theta(t) - u(t)\|^2 \to 0$ for every $T > 0$. The norm is that of $L^2(\mathcal{U})^3$ under (P1) and that of $L^\infty(\mathcal{U})^3$ under (P2).

**Theorem.** Take (P1) with $u_0 \in L^2(\mathcal{U})^3$, or (P2) with $u_0 \in L^\infty(\mathcal{U})^3$. The mild solution is the mean-square limit, uniformly on $[0,T]$, of strong solutions of the problems regularized by the resolvent $\theta\mathcal{R}(\theta)$ of the diffusion operator, as $\theta \to \infty$.

## Remarks

The source's claims beyond the statement above. The source's spatial model calls $\nu$ only $\sigma$-finite, but its contraction estimates use the constant $\nu(\mathbb{Z})$; its non-spatial model in Section 1 takes $\mathbb{Z} \subset [0,\infty)$ with $\nu(\mathbb{Z}) < \infty$ and $C_i > -1$ ((1.3)).

## Related topics

- [Kermack–McKendrick SIR model](../../../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/README.md)

## Sources

- Mohamed Mehdaoui, "Well-posedness results for a new class of stochastic spatio-temporal SIR-type models driven by proportional pure-jump Lévy noise", *Applied Mathematical Modelling* 126 (2024), 543–567, <https://doi.org/10.1016/j.apm.2023.11.017>. Preprint version: arXiv:2303.18239 (2023), Problem (2.4), Definitions 2.4–2.5 (mild and strong solutions), Theorem 3.3, <https://doi.org/10.48550/arXiv.2303.18239>.
