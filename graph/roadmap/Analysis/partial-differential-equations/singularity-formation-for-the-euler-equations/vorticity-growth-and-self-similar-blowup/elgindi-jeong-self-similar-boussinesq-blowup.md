# Elgindi–Jeong finite-time Boussinesq blow-up in sector domains

On the symmetric planar sector domains $\Omega_\gamma = \{x_1 \ge \gamma |x_2|\}$ ($\gamma > 0$) with horizontal gravity along $-e_1$, there exist finite-energy Lipschitz continuous initial velocity and density fields, smooth away from the corner, whose unique local strong solutions to the two-dimensional inviscid Boussinesq equations blow up in finite time.

**Theorem (Elgindi–Jeong).** For any $\gamma > 0$, consider the planar sector domain

$$
\Omega_\gamma := \left\{ (x_1, x_2) \in \mathbb{R}^2 : x_1 \ge \gamma |x_2| \right\}
$$

(opening angle $2\arctan(1/\gamma) < \pi$) with impermeable boundary condition $u \cdot \mathbf{n} = 0$ on $\partial\Omega_\gamma$ and horizontal gravity pushing in the $-e_1$ direction ($\partial_t u + u \cdot \nabla u + \nabla p = (-\rho, 0)^T$, $\partial_t \rho + u \cdot \nabla \rho = 0$). There exists a Banach space $X \subset W^{1,\infty}(\Omega_\gamma)$ of Lipschitz vector/scalar fields such that:

1. **Local well-posedness:** For every $(u_0, \rho_0) \in X$, the 2D Boussinesq system has a unique local strong solution on $[0, T)$ with $T > 0$ depending on $\|(u_0, \rho_0)\|_X$, and all zero-density solutions ($\rho_0 \equiv 0$, i.e. 2D Euler) remain in $X$ globally for all $t \ge 0$.
2. **Finite-time singularity:** There exist finite-energy initial data $(u_0, \rho_0) \in X \cap L^2(\Omega_\gamma)$, which are $C^\infty$-smooth away from the origin $(0, 0)$, such that the unique local strong solution stays finite in $W^{1,\infty}(\Omega_\gamma)$ on $[0, 1)$ and blows up as $t \to 1^-$:

$$
\limsup_{t \to 1^-} \|\nabla u(t)\|_{L^\infty(\Omega_\gamma)} = \limsup_{t \to 1^-} \|\nabla \rho(t)\|_{L^\infty(\Omega_\gamma)} = +\infty.
$$

## Depends on

- [Two-dimensional Boussinesq and three-dimensional axisymmetric Euler analogy](two-dimensional-boussinesq-axisymmetric-euler-analogy.md)

## Proof depends on

- [Two-dimensional Boussinesq and three-dimensional axisymmetric Euler analogy](two-dimensional-boussinesq-axisymmetric-euler-analogy.md)
- [Elgindi–Jeong sector](elgindi-jeong-sector.md)
- [Elgindi–Jeong scale-invariant Hölder spaces](elgindi-jeong-scale-invariant-holder-spaces.md)
- [Elgindi–Jeong Hölder product rule](elgindi-jeong-holder-product-rule.md)
- [Elgindi–Jeong sector Dirichlet Green functions](elgindi-jeong-sector-dirichlet-green-function.md)
- [Elgindi–Jeong sector Poisson existence and uniqueness](elgindi-jeong-sector-poisson-existence-uniqueness.md)
- [Elgindi–Jeong complex-power convention](elgindi-jeong-complex-power-convention.md)

## Expansion

- Prove that for $0<\beta<1/2$, $0<\alpha<1$, $f\in\mathring C^\alpha(\overline{\Omega_\beta})$ on the [sector](elgindi-jeong-sector.md) $\Omega_\beta$, and $\Psi$ the solution of $\Delta\Psi=f$ given by the [existence and uniqueness lemma](elgindi-jeong-sector-poisson-existence-uniqueness.md), one has $\|\nabla^2\Psi\|_{L^\infty}\le C\|f\|_{L^\infty}\bigl(1+\ln(1+c\|f\|_{\mathring C^\alpha}/\|f\|_{L^\infty})\bigr)$ and $\|\nabla^2\Psi\|_{\mathring C^\alpha(\overline{\Omega_\beta})}\le C\|f\|_{\mathring C^\alpha(\overline{\Omega_\beta})}$ (Elgindi and Jeong, 2020, Section 3.1, Lemma 3.5).
- Prove that for $f\in C^\alpha(\overline{\Omega_\beta})$ and $\Psi$ as in the previous step, $|\nabla^2\Psi(x)|\le C\ln(2+|x|)\|f\|_{L^\infty}+C\|f\|_{C^\alpha(\overline{\Omega_\beta})}$, and, when $0<\alpha<1/\beta-2$, $\|\nabla^2\Psi\|_{C^\alpha_*(\overline{\Omega_\beta})}\le C\|f\|_{C^\alpha(\overline{\Omega_\beta})}$ with $C=C(\alpha,\beta)$ (Elgindi and Jeong, 2020, Section 3.1, Lemma 3.6).
- Prove that for $0<\alpha<\min(1/\beta-2,1)$ and $f\in\mathring C^\alpha\cap C^\alpha(\overline{\Omega_\beta})$, $\|\nabla^2\Psi\|_{\mathring C^\alpha\cap C^\alpha(\overline{\Omega_\beta})}\le C(\alpha,\beta)\|f\|_{\mathring C^\alpha\cap C^\alpha(\overline{\Omega_\beta})}$ (Elgindi and Jeong, 2020, Section 3.1, Corollary 3.8).
- Prove that a smooth solution $(\omega,\nabla^\perp\rho)$ of the 2D Boussinesq system on $\Omega_1$ over $[0,t]$, with $\omega_0,\nabla^\perp\rho_0$ in the [scale-invariant Hölder space](elgindi-jeong-scale-invariant-holder-spaces.md) $\mathring C^\alpha(\overline{\Omega_1})$, $\omega_0$ and $\partial_{x_2}\rho_0$ odd and $\partial_{x_1}\rho_0$ even in $x_2$, satisfies $\|\omega_t\|_{\mathring C^\alpha}\le\|\omega_0\|_{\mathring C^\alpha}+C\int_0^t\bigl(\|\nabla^\perp\rho_s\|_{\mathring C^\alpha}+\|\nabla u_s\|_{L^\infty}\|\omega_s\|_{\mathring C^\alpha}\bigr)\,ds$ and $\|\nabla^\perp\rho_t\|_{\mathring C^\alpha}\le\|\nabla^\perp\rho_0\|_{\mathring C^\alpha}+C\int_0^t\bigl(\|\nabla u_s\|_{L^\infty}+\|\nabla\rho_s\|_{L^\infty}\bigr)\bigl(\|\nabla\rho_s\|_{C^\alpha}+\|\omega_s\|_{C^\alpha}\bigr)\,ds$, so both norms stay bounded on an interval whose length depends only on $\|\omega_0\|_{\mathring C^\alpha}$ and $\|\nabla^\perp\rho_0\|_{\mathring C^\alpha}$ (Elgindi and Jeong, 2020, Section 3.2, proof of Theorem 1, a priori estimates).
- Prove that if $\int_0^T\|\nabla u_t\|_{L^\infty}\,dt<\infty$, such a solution extends past $T$ (Elgindi and Jeong, 2020, Section 3.2, proof of Theorem 1, a priori estimates).
- Prove that for initial data as in the a priori step, a solution of the 2D Boussinesq system on $\Omega_1$ exists on the interval given there (Elgindi and Jeong, 2020, Section 3.2, proof of Theorem 1, existence).
- Prove that two such solutions with the same initial data coincide (Elgindi and Jeong, 2020, Section 3.2, proof of Theorem 1, uniqueness).
- Prove that for $\rho_0\equiv0$ the local solution on $\Omega_1$ is global and $\|\omega(t)\|_{\mathring C^\alpha(\overline{\Omega_1})}\le C\exp(C\exp(Ct))$ (used without proof in Elgindi and Jeong, 2020, Remark 1.2, citing T. M. Elgindi and I.-J. Jeong, *Symmetries and critical phenomena in fluids*, Comm. Pure Appl. Math. 73 (2020), 257–316).
- Prove that the ansatz $\omega(t,r,\theta)=g(t,\theta)$, $\rho(t,r,\theta)=rP(t,\theta)$, and $\Psi(t,r,\theta)=r^2G(t,\theta)$ reduces the Boussinesq equations on $\Omega_1$ to $\partial_tg+2G\partial_\theta g=\sin\theta P+\cos\theta\partial_\theta P$, $\partial_tP+2G\partial_\theta P=P\partial_\theta G$, and $\partial_{\theta\theta}G+4G=g$ on $[-\pi/4,\pi/4]$ (Elgindi and Jeong, 2020, Section 4, opening angular system).
- Prove that the angular system is locally well-posed for smooth initial data with $g$ odd and $P$ even (stated without proof in Elgindi and Jeong, 2020, Section 3.3, Proposition 3.13).
- Prove that the angular evolution preserves $g,\partial_\theta g\ge0$ and $P,\partial_\theta P,P+\partial_{\theta\theta}P\ge0$ on $[0,\pi/4]$ for initial data satisfying these inequalities and the stated odd and even symmetries (Elgindi and Jeong, 2020, Section 4.1, positivity and monotonicity lemmas).
- Prove that smooth angular initial data with $g_0$ odd, $g_0,g_0'\ge0$, $P_0$ even, $P_0,P_0',P_0+P_0''\ge0$ on $[0,\pi/4]$, and $P_0(\pi/4)>\sqrt2P_0(0)$ produce finite-time blow-up of the angular system (Elgindi and Jeong, 2020, Section 4.2, proof of the angular blow-up theorem).
- Prove that radial cutoff localization of the blowing-up angular solution produces compactly supported vorticity and density-gradient initial data on $\Omega_1$ whose velocity has finite energy and whose 2D solution retains finite-time blow-up at the corner (Elgindi and Jeong, 2020, Section 5, proof of Theorem C).
- Prove that the cutoff-localized solution on $\Omega_1$, with its blow-up time normalized to $1$, satisfies $\limsup_{t\to1^-}\|\nabla u(t)\|_{L^\infty(\Omega_1)}=\infty$ (Elgindi and Jeong, 2020, Section 5, proof of Theorem C).
- Prove that the local Boussinesq well-posedness, global zero-density Euler evolution, angular reduction, and cutoff-localized finite-energy blow-up claims on $\Omega_1$ extend with $\Omega_1$ replaced by $\Omega_\gamma$ for every $\gamma>0$ (stated without proof in Elgindi and Jeong, 2020, Section 1.3, Remark 1.4).

## Sources

- T. M. Elgindi and I.-J. Jeong, *Finite-time singularity formation for strong solutions to the Boussinesq system*, Ann. PDE 6 (2020), Article 5, Abstract, Section 1.3, Remark 1.4, and Corollary 1.1, [DOI:10.1007/s40818-020-00080-0](https://doi.org/10.1007/s40818-020-00080-0) (author copy: [arXiv:1708.02724v5](https://arxiv.org/abs/1708.02724v5)).
- T. M. Elgindi, *Finite-time singularity formation for $C^{1,\alpha}$ solutions to the incompressible Euler equations on $\mathbb{R}^3$*, Ann. of Math. (2) 194(3) (2021), 647–727, Theorem 1, [DOI:10.4007/annals.2021.194.3.2](https://doi.org/10.4007/annals.2021.194.3.2).
