# Optimal control of vasculature in the Cahn–Hilliard–Keller–Segel tumor model

**Problem.** On a bounded smooth domain $\Omega \subset \mathbb{R}^2$ with $Q = \Omega \times (0,T)$, $H = L^2(\Omega)$, $V = H^1(\Omega)$ and $W = \{v \in H^2(\Omega) : \partial_n v = 0 \text{ on } \partial\Omega\}$, the multi-species Cahn–Hilliard–Keller–Segel tumor model for the tumor phase $\phi$, its chemical potential $\mu$, the vasculature $a$, a nutrient $n$ and an angiogenic signal $\sigma$ reads, with homogeneous Neumann conditions and initial data $(\phi, a, n, \sigma)(0) = (\phi_0, a_0, n_0, \sigma_0)$ (the source's (2.22)–(2.27), stated there in variational form),

$$
\begin{aligned}
&\partial_t \phi - \Delta\mu + \chi_\phi \Delta n = -m\phi + h(\phi), \qquad -\Delta\phi + F'(\phi) = \mu,\\
&\partial_t a - \Delta a + \chi_a \nabla\cdot(a\nabla\sigma) = a - a^2 + u,\\
&\partial_t n - \Delta n - \chi_\phi\,\phi = c_\phi\phi + c_n n + c_\sigma\sigma + c_0, \qquad \partial_t\sigma - \Delta\sigma = (1 - \sigma) + a(\chi_a - \sigma),
\end{aligned}
$$

where $m > 0$, $\chi_\phi, \chi_a \in (0,1)$, $c_\phi, c_n, c_\sigma, c_0 \in \mathbb{R}$, $h \in W^{2,\infty}(\mathbb{R})$, $F = F_1 + F_2$ is the potential of the well-posedness theorem, and the control $u$ is a source of vasculature. Minimize the tracking cost

$$
\mathcal{J}(\phi,u) = \frac{b_1}{2}\int_Q |\phi - \phi_Q|^2 + \frac{b_2}{2}\int_\Omega |\phi(T) - \phi_\Omega|^2 + \frac{b_3}{2}\int_Q |u|^2
$$

over the admissible set

$$
\mathcal{U}_{ad} = \{ u \in L^\infty(Q) : 0 \le u \le u_{\max} \ \text{a.e. in } Q \},
$$

where $b_1, b_2 \ge 0$, $b_3 > 0$, $u_{\max} \in L^\infty(Q)$ is nonnegative, $\phi_Q \in L^2(Q)$ and $\phi_\Omega \in H^1(\Omega)$ are target tumor distributions (clinical targets; the source's (6.3)), and $\phi$ is the tumor component of the unique solution of the state system for the control $u$. The structural and initial-data hypotheses are those of the well-posedness theorem, including its conditions on $\phi_0$ and, when $D(F) = (0,1)$, $\mu_0 = -\Delta\phi_0 + F'(\phi_0) \in W$ (the source's (2.13)–(2.16)).

**Theorem (existence of an optimal control).** The problem has at least one solution: there is $u^* \in \mathcal{U}_{ad}$ with $\mathcal{J}(\phi^*,u^*) \le \mathcal{J}(\phi,u)$ for every $u \in \mathcal{U}_{ad}$.

**Theorem (first-order necessary condition).** Let $u^* \in \mathcal{U}_{ad}$ be optimal and let $(\phi^*, \mu^*, a^*, n^*, \sigma^*)$ be its state, and let $(p_1,\dots,p_5)$ be the unique solution (the source's Theorem 7.3) with $p_1 \in H^1(0,T;V^*) \cap L^\infty(0,T;V) \cap L^2(0,T;W \cap H^3(\Omega))$, $p_2 \in L^2(0,T;V)$, $p_3 \in H^1(0,T;H) \cap L^\infty(0,T;V) \cap L^2(0,T;W)$, $p_4 \in H^1(0,T;V) \cap L^2(0,T;W \cap H^3(\Omega))$ and $p_5 \in H^1(0,T;V^*) \cap L^\infty(0,T;H) \cap L^2(0,T;V)$ of the backward linear adjoint problem (the source's (7.30)–(7.35), with its coefficients $f_{i,j}$ of (7.22)–(7.24) written out): for every $v \in V$ and almost every $t \in (0,T)$,

$$
\begin{aligned}
&-\langle \partial_t p_1, v\rangle + \int_\Omega \nabla p_2\cdot\nabla v + \int_\Omega \big[(m - h'(\phi^*))\,p_1 + F''(\phi^*)\,p_2 - (\chi_\phi + c_\phi)\,p_4\big]\,v = b_1\int_\Omega (\phi^* - \phi_Q)\,v, \qquad \int_\Omega \nabla p_1\cdot\nabla v = \int_\Omega p_2\,v,\\
&-\int_\Omega \partial_t p_3\,v + \int_\Omega \nabla p_3\cdot\nabla v - \chi_a\int_\Omega (\nabla\sigma^*\cdot\nabla p_3)\,v + \int_\Omega \big[(2a^* - 1)\,p_3 + (\sigma^* - \chi_a)\,p_5\big]\,v = 0,\\
&-\int_\Omega \partial_t p_4\,v + \int_\Omega \nabla p_4\cdot\nabla v - \chi_\phi\int_\Omega \nabla p_1\cdot\nabla v - c_n\int_\Omega p_4\,v = 0,\\
&-\langle \partial_t p_5, v\rangle + \int_\Omega \nabla p_5\cdot\nabla v - \chi_a\int_\Omega a^*\,\nabla p_3\cdot\nabla v + \int_\Omega \big[(1 + a^*)\,p_5 - c_\sigma\,p_4\big]\,v = 0,\\
&p_1(T) = b_2\big(\phi^*(T) - \phi_\Omega\big), \qquad (p_3, p_4, p_5)(T) = (0, 0, 0),
\end{aligned}
$$

where $\langle\cdot,\cdot\rangle$ is the pairing of $V^*$ with $V$ (formally $p_2 = -\Delta p_1$, with homogeneous Neumann conditions for every $p_i$). Then

$$
\int_Q (p_3 + b_3 u^*)(u - u^*) \ge 0 \quad \text{for every } u \in \mathcal{U}_{ad},
$$

so $u^*$ is the $L^2(Q)$-orthogonal projection of $-p_3/b_3$ onto $\mathcal{U}_{ad}$, i.e. $u^* = \max\{0, \min\{u_{\max}, -p_3/b_3\}\}$ pointwise. Here $p_3$ is the adjoint variable paired with the vasculature equation.

## Expansion

Existence follows by the direct method: a minimizing sequence is bounded in $L^\infty(Q)$, hence weakly-star compact; the uniform stability estimate (independent of $u$) and compact embeddings let one pass to the limit in the state system, and the cost is weakly lower semicontinuous. For the optimality condition, the control-to-state map is not Fréchet differentiable on an open set in $L^\infty$, but the solution of the linearized system for a direction $h$ with $u^* + h \in \mathcal{U}_{ad}$ satisfies $\|\mathcal{S}(u^* + h) - \mathcal{S}(u^*) - \text{(linearized solution)}\| = o(\|h\|_{L^2(Q)})$, which is enough to differentiate the reduced cost along admissible directions. Introducing the adjoint system removes the linearized state from the derivative and gives the variational inequality. The separation property of $\phi$ keeps $F''(\phi^*)$ bounded, which the linearized and adjoint problems require.

## Depends on

- [Well-posedness of the multi-species Cahn–Hilliard–Keller–Segel tumor model](well-posedness-of-the-multi-species-cahn-hilliard-keller-segel-tumor-model.md)

## Sources

- Pierluigi Colli, Gianni Gilardi, Andrea Signori, Jürgen Sprekels, "Solvability and optimal control of a multi-species Cahn–Hilliard–Keller–Segel tumor growth model", ESAIM: Control, Optimisation and Calculus of Variations 31 (2025), 85, <https://doi.org/10.1051/cocv/2025070>. Published version of arXiv:2407.18162, cited next; locators there refer to the arXiv version.
- Pierluigi Colli, Gianni Gilardi, Andrea Signori, Jürgen Sprekels, "Solvability and optimal control of a multi-species Cahn-Hilliard-Keller-Segel tumor growth model," arXiv 2024. Section 6, Theorem 6.1 (existence of an optimal control); Section 7, Theorems 7.1–7.3 (linearized problem, differentiability of the control-to-state map, adjoint problem) and Theorem 7.4 (necessary optimality condition). <https://doi.org/10.48550/arXiv.2407.18162>
