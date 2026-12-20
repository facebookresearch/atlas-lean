# Pontryagin maximum principle for constrained Mayer problems in Wasserstein spaces

Bonnet–Frankowska prove that every strong local minimizer of a Mayer problem for a controlled non-local continuity equation, with final-point inequality constraints, carries Lagrange multipliers and a state–costate curve of measures that solves a Hamiltonian continuity equation and maximizes the Hamiltonian at almost every time.

Let $d \ge 1$, $T > 0$, let $(U, d_U)$ be a compact metric space, $\mathcal{U} = \{u : [0, T] \to U \text{ measurable}\}$ the open-loop controls, $\mu^0 \in \mathcal{P}_c(\mathbb{R}^d)$, $v : [0, T] \times \mathcal{P}_c(\mathbb{R}^d) \times U \times \mathbb{R}^d \to \mathbb{R}^d$ a controlled non-local velocity field, $\varphi : \mathcal{P}_c(\mathbb{R}^d) \to \mathbb{R}$ a final cost and $\Psi_1, \dots, \Psi_n : \mathcal{P}_c(\mathbb{R}^d) \to \mathbb{R}$ constraint functionals, with $Q_T = \{\mu \in \mathcal{P}_2(\mathbb{R}^d) : \Psi_i(\mu) \le 0 \text{ for all } i\}$; $\mathcal{P}_c(\mathbb{R}^d)$ is viewed in $(\mathcal{P}_1(\mathbb{R}^d), W_1)$. The problem is

$$
(P_{MC}) \qquad \min_{u \in \mathcal{U}} \varphi(\mu(T)) \quad \text{s.t.} \quad \partial_t \mu(t) + \operatorname{div}\bigl(v(t, \mu(t), u(t))\, \mu(t)\bigr) = 0, \quad \mu(0) = \mu^0, \quad \mu(T) \in Q_T.
$$

Hypotheses (CE) and (H), local differentiability, Wasserstein gradients $\nabla \phi(\mu)$, $D_x v$ and $D_\mu v$ are those of the pages [Linearization of non-local continuity equations under initial and additive perturbations](linearization-of-nonlocal-continuity-equation.md) and [Localized Wasserstein subdifferentials and the Hamiltonian of mean-field control](wasserstein-subdifferential-and-symplectic-hamiltonian-flow.md), which also defines the Hamiltonian $\mathbb{H}$ and $J_{2d}$.

**Hypotheses (MCP).** For every $R > 0$, with $K := B(0, R)$:

1. for every $u \in U$, $(t, \mu, x) \mapsto v(t, \mu, u)(x)$ satisfies (H) with $p = 1$ and constants independent of $u$, and $u \mapsto v(t, \mu, u)(x)$ is continuous for almost every $t$ and all $(\mu, x)$;
2. $\varphi$ and $\Psi_1, \dots, \Psi_n$ are Lipschitz in the $W_1$ metric over $\mathcal{P}(K)$ and locally differentiable over $\mathcal{P}_c(\mathbb{R}^d)$, and $x \mapsto \nabla \varphi(\mu)(x)$ and $x \mapsto \nabla \Psi_i(\mu)(x)$ are continuous.

**Definition 4.1.** $(\mu(\cdot), u(\cdot))$ is **admissible** if $u \in \mathcal{U}$ and $\mu(\cdot) \in \mathrm{AC}([0, T], \mathcal{P}_c(\mathbb{R}^d))$ solves the controlled equation with $\mu(0) = \mu^0$ and $\mu(T) \in Q_T$. An admissible pair $(\mu^*, u^*)$ is a **strong local minimizer** if there is $\epsilon > 0$ with $\varphi(\mu^*(T)) \le \varphi(\mu(T))$ for every admissible pair satisfying $\sup_{t \in [0, T]} W_1(\mu^*(t), \mu(t)) \le \epsilon$.

**Theorem (Bonnet–Frankowska, Theorem 4.4).** Let $(\mu^*(\cdot), u^*(\cdot)) \in \mathrm{AC}([0, T], \mathcal{P}_c(\mathbb{R}^d)) \times \mathcal{U}$ be a strong local minimizer for $(P_{MC})$ under hypotheses (MCP). Then there exist $R_r' > 0$, non-trivial Lagrange multipliers $(\lambda_0, \lambda_1, \dots, \lambda_n) \in \{0, 1\} \times \mathbb{R}_+^n$ and a curve $\nu^*(\cdot) \in \mathrm{AC}([0, T], \mathcal{P}(K' \times K'))$, $K' := B(0, R_r')$, such that:

1. (**Hamiltonian flow.**) $\partial_t \nu^*(t) + \operatorname{div}\bigl(J_{2d} \nabla_\nu \mathbb{H}(t, \nu^*(t), u^*(t))\, \nu^*(t)\bigr) = 0$, $\pi_\#^1 \nu^*(t) = \mu^*(t)$ for all $t \in [0, T]$, and $\nu^*(T) = \bigl(\mathrm{Id}, -\lambda_0 \nabla \varphi(\mu^*(T)) - \sum_{i=1}^n \lambda_i \nabla \Psi_i(\mu^*(T))\bigr)_\# \mu^*(T)$, where for almost every $t$ and all $(x, r) \in \mathbb{R}^{2d}$

    $$
    \nabla_\nu \mathbb{H}(t, \nu^*(t), u^*(t))(x, r) = \begin{pmatrix} D_x v\bigl(t, \mu^*(t), u^*(t), x\bigr)^\top r + \int_{\mathbb{R}^{2d}} D_\mu v\bigl(t, \mu^*(t), u^*(t), y\bigr)(x)^\top p\, d\nu^*(t)(y, p) \\ v\bigl(t, \mu^*(t), u^*(t), x\bigr) \end{pmatrix};
    $$

2. (**Complementary slackness.**) $\lambda_i \Psi_i(\mu^*(T)) = 0$ for every $i \in \{1, \dots, n\}$;
3. (**Maximization.**) $\mathbb{H}(t, \nu^*(t), u^*(t)) = \max_{u \in U} \mathbb{H}(t, \nu^*(t), u)$ for almost every $t \in [0, T]$.

## Remarks

The source's claims beyond the statement above. Theorem 4.4 adds a normality criterion: "Moreover, if there exists a map $t \in [0, T] \mapsto w(t) \in T_{\mathrm{co}\, V(t, \mu^*(t))}(v(t, \mu^*(t), u^*(t)))$ satisfying hypotheses (CE) such that the corresponding solution $F \in C^0([0, T] \times K, \mathbb{R}^d)$ of (39) with $F^0 = 0$ satisfies $\langle \nabla \Psi_i(\mu^*(T)), F(T, \Phi_{(T,0)}^{u^*}(\cdot)) \rangle_{L^2(\mu^*(T))} < 0$, for every $i \in I^\circ(\mu^*(T))$, then the PMP is normal, i.e. $\lambda_0 = 1$." Remark 4.2: "an admissible pair is a strong local $W_p$-minimiser if and only if it is a strong local $W_1$-minimiser."

## Depends on

- [Localized Wasserstein subdifferentials and the Hamiltonian of mean-field control](wasserstein-subdifferential-and-symplectic-hamiltonian-flow.md): local differentiability, Wasserstein gradients, $\mathbb{H}$ and $J_{2d}$.
- [Linearization of non-local continuity equations under initial and additive perturbations](linearization-of-nonlocal-continuity-equation.md): hypotheses (CE) and (H).

## Proof depends on

- [Linearization of non-local continuity equations under initial and additive perturbations](linearization-of-nonlocal-continuity-equation.md): the variational linearizations of Step 1 of the proof.

## Sources

- [B. Bonnet and H. Frankowska, Necessary optimality conditions for optimal control problems in Wasserstein spaces, *Appl. Math. Optim.* 84 (2021), 1281–1330](https://doi.org/10.1007/s00245-021-09772-w), Section 4, problem $(P_{MC})$, hypotheses (MCP), Definition 4.1, Remark 4.2, Theorem 4.4 with (71)–(75).
