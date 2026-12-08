# ISS-Lyapunov convergence criterion

This page concerns a mass-action reaction system whose rate constants are driven by a time-varying input that converges. It asks when an ISS-Lyapunov function forces a bounded trajectory of the driven system to converge to the equilibrium of the limiting system.

**Setting.** A generalized mass-action system with $n$ species and $r$ reactions, the $j$-th with source complex $v_{\cdot j}$ and product complex $v'_{\cdot j}$, is driven by an input $u(t)=(u_1(t),\dots,u_r(t))$ with values in a set $\mathbb{U}\subset\mathbb{R}^r_{>0}$:

$$\dot s = f(u(t),s)=\sum_{j=1}^r u_j(t)\,s^{v_{\cdot j}}\bigl(v'_{\cdot j}-v_{\cdot j}\bigr),\qquad s(0)=s_0,$$

where $s\in\mathbb{R}^n_{\ge0}$ is the vector of species concentrations and $s^{v}=\prod_i s_i^{v_i}$. The stoichiometric subspace $\mathscr{S}$ is the span of the reaction vectors $v'_{\cdot j}-v_{\cdot j}$, so $s(t)$ stays in its stoichiometric class $(s_0+\mathscr{S})\cap\mathbb{R}^n_{\ge0}$. $\partial\mathbb{R}^n_{\ge0}$ is the boundary of the nonnegative orthant, and $s(t)\to\partial\mathbb{R}^n_{\ge0}$ means that the distance from $s(t)$ to this boundary tends to $0$. A function is of class $\mathcal{K}_\infty$ if it is continuous, strictly increasing, zero at $0$ and unbounded. An *ISS-Lyapunov function* with respect to $(\bar u,\bar s)\in\mathbb{R}^r_{>0}\times\mathbb{R}^n_{>0}$ is a continuous function $V:\mathbb{R}^n_{\ge0}\to\mathbb{R}_{\ge0}$ that (i) is continuously differentiable on $\mathbb{R}^n_{>0}$; (ii) satisfies $V(s)\to+\infty$ as $|s|\to+\infty$; (iii) has $V(\bar s)=0$ and $V(s)>0$ for $s\neq\bar s$; and (iv) for each compact set $F\subset\mathbb{R}^n_{\ge0}$ admits class $\mathcal{K}_\infty$ functions $\alpha,\rho$ with $\nabla V(s)^\top f(u,s)\le-\alpha(|s-\bar s|)+\rho(|u-\bar u|)$ for all $u\in\mathbb{U}$ and $s\in F\cap(s_0+\mathscr{S})\cap\mathbb{R}^n_{>0}$. The trajectory $s$ is *persistent* if $\liminf_{t\to\infty}s_i(t)>0$ for every species $i$.

**Theorem.** For a mass-action system $\dot s = f(u(t), s)$ driven by an input with $u(t) \to \bar u$, let $s(t)$ be bounded and $\bar s > 0$ the unique equilibrium of $\dot s = f(\bar u, s)$ in its stoichiometric class $(s_0 + \mathscr{S}) \cap \mathbb{R}^n_{>0}$. If $V$ is an ISS-Lyapunov function with respect to $(\bar u, \bar s)$, then either $s(t) \to \bar s$ or $s(t) \to \partial\mathbb{R}^n_{\ge 0}$; if $s$ is persistent, $s(t) \to \bar s$.

## Depends on

None.

## Proof depends on

None.

## Expansion

ISS converts input convergence into state convergence. The only remaining failure mode is drift to the boundary, which persistence excludes.

## Sources

- R. Jiang, C. Gao, D. Dochain, "Structure-conditioned input-to-state stability for layer-by-layer molecular computations in parallel chemical reaction networks", *Automatica* 193 (2026), 113224, Theorem 3.2 and Corollary 3.1, <https://doi.org/10.1016/j.automatica.2026.113224> (preprint arXiv:2512.07116).
