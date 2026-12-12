# Tikhonov reconstruction of early tumour states in a Cahn-Hilliard-reaction-diffusion model

An overview of Agosti, Beretta, Cavaterra, Fornoni and Rocca's inverse problem for a Cahn-Hilliard-reaction-diffusion tumour model: recovering the initial tumour phase field and nutrient from one measurement of the final state. This page states no result of its own: each notion and each result below is on the page linked with it.

## The model

The [model data](../../data.md) are a domain $\Omega\subset\mathbb{R}^N$, a final time $T$, a chemotaxis coefficient $\chi$, a double-well potential $F$, a proliferation function $P$, a treatment profile $h$ and a treatment intensity $c$ on $Q_T=(0,T)\times\Omega$. The tumour phase field $\phi$ ($\phi\approx1$ tumour, $\phi\approx0$ healthy tissue), the chemical potential $\mu$ and the nutrient $\sigma$ solve

$$\partial_t\phi-\Delta\mu=P(\phi)\bigl(\sigma+\chi(1-\phi)-\mu\bigr)-c\,h(\phi),\qquad \mu=-\Delta\phi+F'(\phi)-\chi\sigma,$$

$$\partial_t\sigma-\Delta\sigma+\chi\Delta\phi=-P(\phi)\bigl(\sigma+\chi(1-\phi)-\mu\bigr)+(1-\sigma)$$

with homogeneous Neumann conditions and initial data $(\phi_0,\sigma_0)$, where the [reaction term](../../proliferation.md) is the common factor $P(\phi)(\sigma+\chi(1-\phi)-\mu)$. The [standing hypotheses A1–A6](../../standing-assumptions.md) include $N\in\{2,3\}$, $T>0$, $\chi\ge0$ and that $\Omega$ is open, bounded and has a [boundary of class $C^2$](../../has-c2-boundary.md); that $F\in C^2(\mathbb{R})$ satisfies the coercivity bound $F(y)\ge c_1y^2-c_2$ with $c_1>\chi^2$, a growth bound on $F'$ and [a splitting whose convex part has a power bound on $F_0''$](../../split-convex-a4.md); that $P$ is continuous with [a growth bound](../../growth-a5.md); and that $h$ is continuous and bounded and $c\in L^\infty(Q_T)$.

A [weak solution](../../is-weak-solution-2.md) has $\phi,\sigma\in C^0([0,T];L^2(\Omega))$ attaining the initial data, $\phi,\mu,\sigma\in L^2(0,T;H^1(\Omega))$ and $\phi\in L^2(0,T;H^3(\Omega))\cap L^\infty(0,T;H^1(\Omega))$, and satisfies the three equations in their time-integrated weak forms, each tested against every $\zeta\in H^1(\Omega)$, so that the Neumann conditions enter through the test functions. A [strong solution](../../is-strong-solution.md) is a weak one with $\phi\in H^1(0,T;L^2)\cap L^2(0,T;H^4)$, $\mu\in L^2(0,T;H^2)$ and $\sigma\in H^1(0,T;L^2)\cap L^2(0,T;H^2)$. The spaces carry explicit witnesses: [weak gradients](../../is-weak-gradient.md), [$L^2(0,T;H^1)$](../../is-l2-h1.md), [$L^2(0,T;H^k)$](../../mem-l2-hk.md), [$L^2(Q_T)$](../../mem-l2-q.md), [an $L^2$ time derivative](../../has-l2-time-deriv.md) and [continuity in time with values in $L^2$](../../is-l2-continuous.md). The [Neumann space $W$](../../mem-neumann-h2.md), where the [weak Laplacian](../../is-l2-weak-laplacian.md) is the second witness, holds the initial phase fields of the backward uniqueness statement, and [$L^2(0,T;W)$](../../is-l2-w.md) the solutions of the linearized and adjoint systems.

The statements below quantify over the weak solutions with the given data, not over a solution map; where the source's hypotheses make the weak solution unique, they are statements about its map $\mathcal{R}(\phi_0,\sigma_0)=(\phi(T),\sigma(T))$.

## The Tikhonov problem

The [admissible initial data](../../is-admissible.md) are $\phi_0\in H^1(\Omega)$ and $\sigma_0\in L^2(\Omega)$ with $0\le\phi_0\le1$ and $0\le\sigma_0\le1$ almost everywhere. With the [Ginzburg-Landau energy](../../ginzburg-landau.md) $E(\phi_0)=\int_\Omega\bigl(F(\phi_0)+\tfrac12|\nabla\phi_0|^2\bigr)$, the [Tikhonov functional](../../tikhonov-cost.md) of initial data and a final state is

$$\frac{\lambda_1}{2}\|\phi(T)-\phi_{\mathrm{meas}}\|^2_{L^2}+\alpha_1E(\phi_0)+\frac{\lambda_2}{2}\|\sigma(T)-\sigma_{\mathrm{meas}}\|^2_{L^2}+\frac{\alpha_2}{2}\|\sigma_0\|^2_{L^2},$$

which is [nonnegative](../../tikhonov-cost-nonneg.md) for a nonnegative $F$ and nonnegative weights.

## The results

- [Backward uniqueness](../../backward-uniqueness.md): under A1–A6 with $F\in C^4(\mathbb{R})$, $P,h\in C^1(\mathbb{R})$, the growth bound on $P$ with exponent $q\in[1,2]$ and $\chi^2<2$, two strong solutions whose initial data are in the [Neumann space](../../mem-neumann-h2.md) and in $H^1(\Omega)$ and whose phase fields and nutrients agree almost everywhere at time $T$ have phase fields and nutrients that agree almost everywhere at every time of $[0,T]$, and in particular the same initial data.
- [Existence of a Tikhonov reconstruction](../../exists-tikhonov-minimizer.md): under A1–A6, with $\lambda_1,\lambda_2,\alpha_2\ge0$, $\alpha_1>0$ and measurements in $L^2(\Omega)$, some admissible initial data and some weak solution issued from them minimize the functional over all admissible data and all weak solutions issued from them. The source states this under its hypothesis C1, "$\lambda_1, \lambda_2, \alpha_1, \alpha_2 \ge 0$, but not all equal to $0$" (the preprint, arXiv:2409.15925v1, Section 5, Theorem 5.2); the linked statement assumes $\alpha_1>0$, which is what its proof's uniform bound on the gradients of the minimizing initial phase fields uses.
- [The optimality system](../../tikhonov-optimality-system.md): under A1–A6 with weights $\ge0$ not all zero, measurements in $L^2(\Omega)$, $F\in C^3(\mathbb{R})$ whose splitting has exponent $s\in[2,4]$, and $P,h\in$ [$W^{2,\infty}(\mathbb{R})$](../../is-w2-infty.md), the [linearized system](../../is-linearized-solution-2.md) at a weak solution with data in $H^1(\Omega)\times L^2(\Omega)$ is solvable for every increment in $H^1(\Omega)\times L^2(\Omega)$, its solution is unique, its final state is bounded by the increment, and it approximates the change of the final state to first order; for admissible data, the [adjoint system](../../is-adjoint-solution.md) with final data driven by the misfits $\lambda_1(\phi(T)-\phi_{\mathrm{meas}})$ and $\lambda_2(\sigma(T)-\sigma_{\mathrm{meas}})$ is uniquely solvable; and every minimizer $(\bar\phi_0,\bar\sigma_0)$ satisfies the variational inequality

$$\int_\Omega p(0)(\phi_0-\bar\phi_0)+\alpha_1\bigl(F'(\bar\phi_0)(\phi_0-\bar\phi_0)+\nabla\bar\phi_0\cdot\nabla(\phi_0-\bar\phi_0)\bigr)\,dx+\int_\Omega\bigl(r(0)+\alpha_2\bar\sigma_0\bigr)(\sigma_0-\bar\sigma_0)\,dx\ \ge\ 0$$

for all admissible $(\phi_0,\sigma_0)$, where $(p,q,r)$ solves the adjoint system. The linearization uses the [coefficient of the linearized reaction](../../lin-coeff.md).

## How the source argues

Backward parabolic problems are severely ill-posed, and the Ginzburg-Landau term is the phase-field version of the interface perimeter, suited to initial states made of well-separated phases. Backward uniqueness follows the log-convexity (Agmon-Nirenberg) method: for the difference of two solutions, the ratio of the Dirichlet-type energy to the $L^2$ norm satisfies a differential inequality, so a solution vanishing at $T$ vanishes identically; the condition $\chi^2<2$ controls the chemotactic cross terms. Existence of a minimizer follows a minimizing sequence: the constraints bound it in $L^\infty$, a bound on the functional along it bounds the gradients of its phase fields in $L^2$ through the Ginzburg-Landau term, the corresponding weak solutions are bounded in their spaces, so that Aubin-Lions-Simon compactness lets one pass to the limit in the weak formulation, and the functional is weakly lower semicontinuous. Differentiating the functional along the solution map and transposing the linearized system yields the adjoint equations and the variational inequality, which drives a projected-gradient reconstruction algorithm.

## Sources

- Abramo Agosti, Elena Beretta, Cecilia Cavaterra, Matteo Fornoni and Elisabetta Rocca, *Identifying early tumour states in a Cahn-Hilliard-reaction-diffusion model*, arXiv:2409.15925 (Theorems 3.2 and 3.3, Theorem 4.4, Corollary 4.7, Theorems 5.2, 5.5, 5.6 and 5.8). <https://doi.org/10.48550/arXiv.2409.15925> Published version: Mathematical Models and Methods in Applied Sciences 35 (2025) 2329–2394, <https://doi.org/10.1142/s0218202525500411>.
