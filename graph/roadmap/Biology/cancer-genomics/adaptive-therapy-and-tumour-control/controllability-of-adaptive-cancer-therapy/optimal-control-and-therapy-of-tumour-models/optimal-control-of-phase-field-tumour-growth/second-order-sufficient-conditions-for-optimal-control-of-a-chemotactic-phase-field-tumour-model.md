# Second-order sufficient conditions for optimal control of a chemotactic phase-field tumour model

**Setting.** On a smooth bounded domain $\Omega \subset \mathbb R^3$ and time horizon $(0,T)$, with $Q = \Omega \times (0,T)$, the tumour fraction $\varphi \in [-1,1]$, chemical potential $\mu$ and nutrient $\sigma$ satisfy the viscous Cahn–Hilliard–reaction–diffusion system with chemotaxis

$$\alpha\partial_t\mu + \partial_t\varphi - \Delta\mu = P(\varphi)\big(\sigma + \chi(1-\varphi) - \mu\big) - \mathbb h(\varphi)u_1,$$

$$\beta\partial_t\varphi - \Delta\varphi + F'(\varphi) = \mu + \chi\sigma, \qquad \partial_t\sigma - \Delta\sigma = -\chi\Delta\varphi - P(\varphi)\big(\sigma + \chi(1-\varphi) - \mu\big) + u_2,$$

with homogeneous Neumann conditions and initial data, where $\alpha,\beta > 0$, $P$ is a proliferation function, $\chi > 0$ the chemotactic sensitivity, $F$ a double-well potential (possibly singular, e.g. logarithmic), $u_1$ a cytotoxic drug acting through $\mathbb h(\varphi)$ and $u_2$ a nutrient supply. The **control problem** is to minimize

$$\mathcal J = \frac{b_1}{2}\int_Q |\varphi - \hat\varphi_Q|^2 + \frac{b_2}{2}\int_\Omega |\varphi(T) - \hat\varphi_\Omega|^2 + \frac{b_0}{2}\int_Q |\mathbf u|^2$$

over the box (the source's (C3)) $\mathcal U_{ad} = \{\mathbf u = (u_1,u_2) \in L^\infty(Q)^2 : \underline u_i \le u_i \le \hat u_i \text{ a.e. in } Q,\ i = 1,2\}$ with given $\underline u_i, \hat u_i \in L^\infty(Q)$, $\underline u_i \le \hat u_i$, and with $b_1, b_2 \ge 0$, $b_0 > 0$, $\hat\varphi_Q \in L^2(Q)$, $\hat\varphi_\Omega \in L^2(\Omega)$.

**Assumptions.** (W1) $\alpha$, $\beta$, $\chi$ are positive constants. (W2) $F = F_1 + F_2$ with $F_1$ as in (S1) and $F_2 \in C^1(\mathbb R)$ with Lipschitz continuous derivative (implied by (S1)). (W3)–(W4) $P$ and $\mathbb h$ are nonnegative, bounded and Lipschitz continuous on $\mathbb R$; the source postulates (S1)–(S4) in addition to (W1)–(W4). (S1) $F = F_1 + F_2$, where $F_1 : \mathbb R \to [0,+\infty]$ is convex and lower semicontinuous with $F_1(0) = 0$, and $F_2 \in C^5(\mathbb R)$ has a Lipschitz continuous derivative. (S2) There is an interval $(r_-,r_+)$ with $-\infty \le r_- < 0 < r_+ \le +\infty$ on which $F_1$ is of class $C^5$. (S3) $\lim_{r\to r_\pm}F'(r) = \pm\infty$. (S4) $P, \mathbb h \in C^3(\mathbb R) \cap W^{3,\infty}(\mathbb R)$, and $\mathbb h$ is positive on $(r_-,r_+)$. The initial data satisfy (2.33): $\mu_0, \sigma_0 \in H^1(\Omega) \cap L^\infty(\Omega)$ and $\varphi_0 \in H^2(\Omega)$ with $\partial_n\varphi_0 = 0$ on $\partial\Omega$; and (2.34): $r_- < \min_{\overline\Omega}\varphi_0 \le \max_{\overline\Omega}\varphi_0 < r_+$.

**Theorem.** Under (W1)–(W4), (S1)–(S4), (2.33)–(2.34) and (C3):
1. (Theorems 2.2 and 3.1) The state system is well posed, the control-to-state map $\mathcal S$ is defined on a neighbourhood of $\mathcal U_{ad}$, and the problem admits a minimizer.
2. (Theorems 4.1–4.4) $\mathcal S$ is twice continuously Fréchet differentiable; the first and second derivatives are the unique solutions of the linearized and bilinearized systems, and both are Lipschitz continuous in the control.
3. (Theorems 5.1–5.3) Let $\bar{\mathbf u}$ be optimal with state $(\bar\mu,\bar\varphi,\bar\sigma)$, and let $(p,q,r)$ be its adjoint state, the unique solution of the backward system (5.4)–(5.8)

$$-\partial_tp - \beta\partial_tq - \Delta q + \chi\Delta r + F''(\bar\varphi)q + \mathbb h'(\bar\varphi)\bar u_1p - P'(\bar\varphi)\big(\bar\sigma + \chi(1-\bar\varphi) - \bar\mu\big)(p-r) + \chi P(\bar\varphi)(p-r) = b_1(\bar\varphi - \hat\varphi_Q),$$

$$-\alpha\partial_tp - \Delta p - q + P(\bar\varphi)(p-r) = 0, \qquad -\partial_tr - \Delta r - \chi q - P(\bar\varphi)(p-r) = 0,$$

with $\partial_np = \partial_nq = \partial_nr = 0$ on $\partial\Omega$, $(p+\beta q)(T) = b_2(\bar\varphi(T) - \hat\varphi_\Omega)$, $\alpha p(T) = 0$ and $r(T) = 0$ (the first equation holds in a weak sense when $b_2 > 0$). Then, with $\mathbf d = (-\mathbb h(\bar\varphi)p,\ r)$,

$$\int_Q (\mathbf d + b_0\bar{\mathbf u})\cdot(\mathbf u - \bar{\mathbf u}) \ge 0 \quad \forall\,\mathbf u \in \mathcal U_{ad},$$

so $\bar{\mathbf u}$ is the $L^2(Q)^2$-orthogonal projection of $-b_0^{-1}\mathbf d$ onto $\mathcal U_{ad}$.
4. (Theorem 6.1) Assume in addition (C4) $b_2 = 0$. For $\tau > 0$ let $A^1_\tau = \{\lvert -\mathbb h(\bar\varphi)p + b_0\bar u_1\rvert > \tau\}$ and $A^2_\tau = \{\lvert r + b_0\bar u_2\rvert > \tau\}$ (the strongly active sets of the source's Section 6), and let the $\tau$-critical cone $C_\tau(\bar{\mathbf u})$ of (6.7)–(6.9) be the set of $\mathbf h = (h_1,h_2) \in L^\infty(Q)^2$ such that, for $i = 1,2$, $h_i = 0$ a.e. on $A^i_\tau$, $h_i \ge 0$ a.e. where $\bar u_i = \underline u_i$ outside $A^i_\tau$, and $h_i \le 0$ a.e. where $\bar u_i = \hat u_i$ outside $A^i_\tau$. If an admissible $\bar{\mathbf u}$ satisfies the first-order condition and the coercivity condition (6.10), namely there are $\delta, \tau > 0$ with $D^2\mathcal J_{red}(\bar{\mathbf u})(\mathbf h,\mathbf h) \ge \delta\lVert\mathbf h\rVert^2_{L^2(Q)^2}$ for all $\mathbf h \in C_\tau(\bar{\mathbf u})$, then there are $\varepsilon_1,\varepsilon_2 > 0$ with $\mathcal J_{red}(\mathbf u) \ge \mathcal J_{red}(\bar{\mathbf u}) + \varepsilon_1\lVert\mathbf u - \bar{\mathbf u}\rVert^2_{L^2(Q)^2}$ for every $\mathbf u \in \mathcal U_{ad}$ with $\lVert\mathbf u - \bar{\mathbf u}\rVert_{L^\infty(Q)^2} \le \varepsilon_2$; in particular $\bar{\mathbf u}$ is locally optimal. The source's statement of Theorem 6.1 does not list (6.10) among its hypotheses and prints the growth estimate "for every $\mathbf u \in \mathcal U$" with $\mathcal U = L^\infty(Q)^2$; its proof starts from an arbitrary $\mathbf u \in \mathcal U_{ad}$ and follows a standard second-order argument based on (6.10), which is stated just before the theorem, and the estimate cannot be expected outside $\mathcal U_{ad}$ because the first-order condition only controls admissible directions.

## Expansion

The viscosity terms $\alpha\partial_t\mu$ and $\beta\partial_t\varphi$ give enough parabolic regularity that $\varphi$ stays uniformly away from $\pm1$ even for singular potentials, so $F'$, $F''$ and $F^{(3)}$ are bounded along solutions; this separation property is what makes the control-to-state map twice differentiable. The first-order condition follows from the variational inequality for the reduced cost by introducing the adjoint system, which removes the linearized state. Because the control space $L^\infty$ differs from the space $L^2$ in which the quadratic growth holds (the two-norm discrepancy), the second-order argument combines Lipschitz bounds on $D\mathcal S$ and $D^2\mathcal S$ with a Taylor expansion of the reduced cost. Second-order sufficient conditions are the standard prerequisite for stability of optimal treatment schedules and convergence of numerical optimization.

## Sources

- Pierluigi Colli, Andrea Signori and Jürgen Sprekels, "Second-order analysis of an optimal control problem in a phase field tumor growth model with singular potentials and chemotaxis", arXiv:2009.07574 (2020), Section 1 (problem (CP) and state system), Theorems 2.2, 3.1, 4.1–4.4, 5.1–5.3 and 6.1, <https://doi.org/10.48550/arXiv.2009.07574>. Published version: ESAIM Control Optim. Calc. Var. 27 (2021), paper No. 73, pp. 1-46, <https://doi.org/10.1051/cocv/2021072>.
