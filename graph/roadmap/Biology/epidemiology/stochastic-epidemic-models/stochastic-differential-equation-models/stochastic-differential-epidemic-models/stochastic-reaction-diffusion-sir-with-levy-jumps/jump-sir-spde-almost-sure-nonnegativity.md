# Jump SIR SPDE almost-sure nonnegativity

This page is about the biological feasibility of the stochastic reaction–diffusion SIR model with Lévy jumps. It asks whether the mild solution keeps its susceptible, infected and recovered densities nonnegative when the initial data are nonnegative.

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

The incidence $F : [0,\infty)^2 \to [0,\infty)$ is in one of two incidence classes.
- **(P1)** $F$ is globally Lipschitz: there is $L_F > 0$ with $|F(s_1, i_1) - F(s_2, i_2)| \le L_F\bigl(|s_1 - s_2|^2 + |i_1 - i_2|^2\bigr)^{1/2}$, and $F(0, i) = 0$ for every $i \ge 0$. An example is standard incidence $\beta(x)\,si/(s+i)$, set to $0$ where $s + i = 0$, with $\beta$ a positive essentially bounded transmission rate.
- **(P2)** $F$ is locally Lipschitz, and $F(s, i) \le C_F s$ for a constant $C_F > 0$. This bound already gives $F(0, i) = 0$ for every $i \ge 0$.

So in both classes there is no new infection where there are no susceptibles. In (P1), the condition $F(0, i) = 0$ is part of the hypothesis, because global Lipschitz continuity alone does not give positivity. For example, the constant incidence $F \equiv 2$ is globally Lipschitz. Take it with $\Lambda = \mu = \gamma = 1$, $\mathcal{C}_i \equiv 0$, and constant data $S_0 = 0$, $I_0 = 1$, $R_0 = 0$. Then the drift of $S$ at $S = 0$ is $-1$, so $S$ becomes negative at once.

**Mild solution.** Write $u = (S, I, R)$ and $u_0 = (S_0, I_0, R_0)$. Let $\mathcal{A} = \mathrm{diag}(d_1\Delta, d_2\Delta, d_3\Delta)$, with the Neumann conditions, be the diffusion operator. Let $\mathcal{S}(t)$ be the semigroup that $\mathcal{A}$ generates, which is the Neumann heat semigroup. Set $\mathcal{F}(u) = \bigl(\Lambda - \mu S - F(S, I),\; F(S, I) - (\mu + \gamma) I,\; \gamma I - \mu R\bigr)$ and $\mathcal{G}(z, u) = \bigl(\mathcal{C}_1(z, \cdot) S,\; \mathcal{C}_2(z, \cdot) I,\; \mathcal{C}_3(z, \cdot) R\bigr)$.

The mild solution is the pathwise unique global càdlàg process with $u(t) = \mathcal{S}(t)u_0 + \int_0^t \mathcal{S}(t-s)\mathcal{F}(u(s))\,ds + \int_0^t\!\int_{\mathbb{Z}} \mathcal{S}(t-s)\mathcal{G}(z, u(s-))\,\tilde N(ds, dz)$. Under (P1) with $u_0 \in L^2(\mathcal{U})^3$, [Jump SIR SPDE well-posedness, Lipschitz incidence](jump-sir-spde-well-posedness-lipschitz-incidence.md) gives it. Under (P2) with $u_0 \in L^\infty(\mathcal{U})^3$, [Jump SIR SPDE well-posedness, locally Lipschitz F](jump-sir-spde-well-posedness-locally-lipschitz-f.md) gives it.

The mild solution stays almost surely nonnegative if, almost surely, $S(t,x)$, $I(t,x)$ and $R(t,x)$ are $\ge 0$ for all $t \ge 0$ and almost every $x \in \mathcal{U}$.

A jump multiplies a compartment by $1 + \mathcal{C}_i$. So the hypothesis $\mathcal{C}_i > -1$ makes sure that a jump never makes a compartment negative. Without this hypothesis, nonnegativity can fail. For example, if $\mathcal{C}_1 \equiv -2$ and $\nu(\mathbb{Z}) > 0$, each jump multiplies $S$ by $-1$.

**Theorem.** Let $u$ be the mild solution, under (P1) or (P2) as stated on this page, so that $F(0, i) = 0$ for every $i \ge 0$, with nonnegative initial data $u_0$. If in addition $\mathcal{C}_i > -1$ for each $i$, then for both incidence classes the mild solution stays almost surely nonnegative.

## Remarks

The source's claims beyond the statement above. The source's Theorem 4.1 states this (as almost sure positivity) without the hypothesis $\mathcal{C}_i > -1$, which the claim needs (see the example above). The source's spatial model calls $\nu$ only $\sigma$-finite, but its contraction estimates use the constant $\nu(\mathbb{Z})$; its non-spatial model in Section 1 takes $\mathbb{Z} \subset [0,\infty)$ with $\nu(\mathbb{Z}) < \infty$ and $C_i > -1$ ((1.3)).

## Related topics

- [Kermack–McKendrick SIR model](../../../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/README.md)

## Sources

- Mohamed Mehdaoui, "Well-posedness results for a new class of stochastic spatio-temporal SIR-type models driven by proportional pure-jump Lévy noise", *Applied Mathematical Modelling* 126 (2024), 543–567, <https://doi.org/10.1016/j.apm.2023.11.017>. Preprint version: arXiv:2303.18239 (2023), Problem (2.4) and Definition 2.4 (mild solution), Theorem 4.1, <https://doi.org/10.48550/arXiv.2303.18239>.
