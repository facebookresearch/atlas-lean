# Sparsity of optimal drug schedules in an elastic phase-field tumour model

**State system.** On a bounded domain $\Omega \subset \mathbb R^d$ ($d = 2,3$) whose boundary is of class $C^{1,1}$ or which is convex, with boundary split into relatively open parts $\Gamma_D$ (clamped) and $\Gamma_N$ (traction) of positive surface measure, let $\varphi$ be a phase field ($\varphi = 1$ tumour, $\varphi = -1$ healthy tissue), $\mu$ the chemical potential, $\sigma$ the nutrient and $\mathbf u$ the displacement with strain $\mathcal E(\mathbf u) = \tfrac12(\nabla\mathbf u + \nabla\mathbf u^\top)$. In $Q = \Omega\times(0,T)$:

$$\varphi_t = \Delta\mu + U(\varphi,\sigma,\mathcal E(\mathbf u)), \qquad \mu = -\Delta\varphi + \Psi'(\varphi) - \chi\sigma - \mathcal C(\mathcal E(\mathbf u) - \bar{\mathcal E} - \varphi\mathcal E^*) : \mathcal E^*,$$

$$\beta\sigma_t = \Delta\sigma + S(\varphi,\sigma), \qquad \mathbf 0 = \operatorname{div}\big(\mathcal C(\mathcal E(\mathbf u) - \bar{\mathcal E} - \varphi\mathcal E^*)\big),$$

with $\beta \ge 0$, a symmetric positive definite elasticity tensor $\mathcal C$ and Vegard's law for the eigenstrain. Boundary conditions are no-flux for $\varphi,\mu$, the Robin condition $\partial_n\sigma + \kappa(\sigma - w_1) = 0$, $\mathbf u = \mathbf 0$ on $\Gamma_D$ and a prescribed traction on $\Gamma_N$. Growth and nutrient terms are

$$U = \lambda_p\,\sigma f(\varphi)\, g\big(\mathcal C(\mathcal E(\mathbf u) - \bar{\mathcal E} - \varphi\mathcal E^*)\big) - (\lambda_a + w_2(t))\,k(\varphi), \qquad S = -h(\varphi)\big(\lambda_c\sigma - w_3(t)\big) + B(\sigma_c - \sigma),$$

with bounded Lipschitz $f,g,h,k$: $w_2(t)$ is a cytotoxic drug raising apoptosis, $w_3(t)$ a nutrient-modulating drug, and $w_1$ the boundary nutrient supply.

**Control problem.** Minimize

$$J = \frac{\alpha_\Omega}{2}\|\varphi(T) - \varphi_\Omega\|^2_{L^2(\Omega)} + \frac{\alpha_Q}{2}\|\varphi - \varphi_Q\|^2_{L^2(Q)} + \frac{\alpha_{\mathcal E}}{2}\int_Q n(x,\varphi)\,|\mathcal C(\mathcal E(\mathbf u) - \bar{\mathcal E} - \varphi\mathcal E^*)|^2 + \sum_{i=1}^3 \frac{\gamma_i}{2}\|w_i\|_{L^2}^2 + \gamma_4\|w_2\|_{L^1(0,T)} + \gamma_5\|w_3\|_{L^1(0,T)}$$

over box-constrained controls: the boundary supply ranges over $\{w_1 \in L^\infty(\Sigma) : \underline w_1 \le w_1 \le \overline w_1 \text{ a.e. on } \Sigma\}$, $\Sigma = \partial\Omega \times (0,T)$, with fixed $\underline w_1, \overline w_1 \in L^\infty(\Sigma)$, $\underline w_1 \le \overline w_1$ a.e. on $\Sigma$ (the source's (2.2)), and the drug controls are non-negative, $w_i \in L^\infty(0,T)$ with $0 \le w_i(t) \le \overline w$ for a.e. $t \in (0,T)$, $i = 2,3$, for a fixed constant $\overline w > 0$ (the source's (5.1)). For $\overline w = 0$ the only admissible drug schedule is $w_i \equiv 0$, so the "$\Rightarrow$" half of each sparsity equivalence below can fail.

**Hypotheses** (the source's (A1)–(A8), assumed by its Theorems 2, 3, 5 and 7):

- (A1) the traction $\mathbf g \in L^2(\Gamma_N)^d$ is given; $\beta, B, \kappa, \chi, \lambda_a, \lambda_p, \lambda_c, \sigma_c$ are non-negative constants, with $B$ or $\kappa$ non-zero if $\beta = 0$; $\bar{\mathcal E}$ and $\mathcal E^*$ are constant symmetric second-order tensors, and $\mathcal C$ is a constant symmetric fourth-order tensor with $\mathcal E : \mathcal C\mathcal E \ge c_0|\mathcal E|^2$ for all symmetric $\mathcal E$ and some $c_0 > 0$;
- (A2) $\Psi = \Psi_1 + \Psi_2 \ge 0$ with $\Psi_i \in C^3(\mathbb R)$, $\Psi_1$ convex and non-negative, and for all $r, z$: $|\Psi_2''(r)| \le C$, $|\Psi_1'''(r)| \le C(1+|r|)$, $|\Psi'(r) - \Psi'(z)| \le C(1+|r|^2+|z|^2)|r-z|$, $|\Psi''(r) - \Psi''(z)| \le C(1+|r|+|z|)|r-z|$;
- (A3) $f, h, k \in W^{1,\infty}(\mathbb R)$ and $g \in W^{1,\infty}(\mathbb R^{d\times d})$, with $h \ge 0$;
- (A4) the drug controls $w_2, w_3$ lie in $L^\infty(0,T)$ (true for the admissible sets above);
- (A5) $\varphi_0 \in H^1(\Omega)$ and $\sigma_0 \in L^2(\Omega)$ with $0 \le \sigma_0 \le M$ a.e. in $\Omega$, where $M = \max(\sigma_c, \|w_1\|_{L^\infty(\Sigma)})$, and the $w_1$ box satisfies $\max(\|\underline w_1\|_{L^\infty(\Sigma)}, \|\overline w_1\|_{L^\infty(\Sigma)}) \le M$ (the source's (2.2));
- (A6) $f, h, k \in C^2(\mathbb R) \cap W^{2,\infty}(\mathbb R)$, $g \in C^2(\mathbb R^{d\times d}) \cap W^{2,\infty}(\mathbb R^{d\times d})$, and $n : \Omega \times \mathbb R \to \mathbb R$ is a Carathéodory function with $n(x,\cdot) \in C^1(\mathbb R) \cap W^{1,\infty}(\mathbb R)$ non-negative for a.e. $x$;
- (A7) the weights $\alpha_Q, \alpha_\Omega, \alpha_{\mathcal E}, \gamma_1, \dots, \gamma_5$ are non-negative and not all zero, with $\gamma_2 > 0$ if $\gamma_4 > 0$ and $\gamma_3 > 0$ if $\gamma_5 > 0$;
- (A8) the targets satisfy $\varphi_Q \in L^2(Q)$ and $\varphi_\Omega \in L^2(\Omega)$.

**Adjoint system** (the source's (4.15) and Theorem 6). For an admissible $\mathbf w^* = (w_1^*, w_2^*, w_3^*)$ with state $(\varphi, \mu, \sigma, \mathbf u)$, write $\mathcal W_{,\mathcal E} = \mathcal C(\mathcal E(\mathbf u) - \bar{\mathcal E} - \varphi\mathcal E^*)$, $n'(\cdot,\varphi) = \frac{\partial n}{\partial \varphi}(\cdot,\varphi)$, $H^2_{\mathbf n}(\Omega) = \{f \in H^2(\Omega) : \partial_{\mathbf n} f = 0 \text{ on } \partial\Omega\}$, $X(\Omega) = \{\mathbf f \in H^1(\Omega)^d : \mathbf f = \mathbf 0 \text{ on } \Gamma_D\}$, $(\cdot,\cdot)$ and $(\cdot,\cdot)_{\partial\Omega}$ for the inner products of $L^2(\Omega)$ and $L^2(\partial\Omega)$, $\langle\cdot,\cdot\rangle_{H^2}$ and $\langle\cdot,\cdot\rangle$ for the duality pairings of $H^2_{\mathbf n}(\Omega)'$ with $H^2_{\mathbf n}(\Omega)$ and of $H^1(\Omega)'$ with $H^1(\Omega)$, and

$$\begin{aligned} f_1 &= \alpha_Q(\varphi - \varphi_Q) + \tfrac{\alpha_{\mathcal E}}{2}\,n'(\cdot,\varphi)\,|\mathcal W_{,\mathcal E}|^2 - \alpha_{\mathcal E}\,n(\cdot,\varphi)\,\mathcal W_{,\mathcal E} : \mathcal C\mathcal E^*, \qquad \mathbf f_2 = -\operatorname{div}\big(\alpha_{\mathcal E}\,n(\cdot,\varphi)\,\mathcal C\mathcal W_{,\mathcal E}\big), \\ \mathcal G &= \Psi''(\varphi)\,q + (\lambda_a + w_2^*)\,k'(\varphi)\,p + q\,\mathcal C\mathcal E^* : \mathcal E^* - \lambda_p\,\sigma\,p\,\big(f'(\varphi)\,g(\mathcal W_{,\mathcal E}) - f(\varphi)\,g'(\mathcal W_{,\mathcal E}) : \mathcal C\mathcal E^*\big) + h'(\varphi)(\lambda_c\sigma - w_3^*)\,r + \mathcal C\mathcal E^* : \mathcal E(\mathbf s), \\ \mathcal K &= h(\varphi)\,\lambda_c\,r - \lambda_p\,f(\varphi)\,g(\mathcal W_{,\mathcal E})\,p - \chi\,q, \qquad \mathcal H = q\,\mathcal E^* + \lambda_p\,p\,\sigma\,f(\varphi)\,g'(\mathcal W_{,\mathcal E}). \end{aligned}$$

The adjoint variables are the unique $(p,q,r,\mathbf s)$ with $p \in H^1(0,T;H^2_{\mathbf n}(\Omega)') \cap L^2(0,T;H^2_{\mathbf n}(\Omega))$, $q \in L^2(Q)$, $r \in L^2(0,T;H^1(\Omega))$ (and $r \in H^1(0,T;H^1(\Omega)')$ if $\beta > 0$), $\mathbf s \in L^2(0,T;X(\Omega))$, with terminal data $p(T) = \alpha_\Omega(\varphi(T) - \varphi_\Omega)$ and, if $\beta > 0$, $r(T) = 0$, such that

$$\begin{aligned} 0 &= \int_0^T -\langle p_t, \zeta\rangle_{H^2} - (q, \Delta\zeta) + (\mathcal G - f_1, \zeta)\,dt, \qquad 0 = \int_0^T -(q, \phi) + (\nabla p, \nabla\phi)\,dt, \\ 0 &= \int_0^T \beta\langle -r_t, \phi\rangle + (\nabla r, \nabla\phi) + (Br, \phi) + \kappa\,(r, \phi)_{\partial\Omega} + (\mathcal K, \phi)\,dt, \qquad 0 = \int_0^T (\mathcal C(\mathcal E(\mathbf s) + \mathcal H), \nabla\boldsymbol\eta) + (\alpha_{\mathcal E}\,n(\cdot,\varphi)\,\mathcal C\mathcal W_{,\mathcal E}, \nabla\boldsymbol\eta)\,dt \end{aligned}$$

for all $\zeta \in L^2(0,T;H^2_{\mathbf n}(\Omega))$, $\phi \in L^2(0,T;H^1(\Omega))$ and $\boldsymbol\eta \in L^2(0,T;X(\Omega))$. Its strong form (4.15) reads $-p_t - \Delta q + \mathcal G = f_1$, $q = -\Delta p$, $-\beta r_t - \Delta r + Br + \mathcal K = 0$, $\operatorname{div}(\mathcal C(\mathcal E(\mathbf s) + \mathcal H)) = \mathbf f_2$ in $Q$, with $\partial_{\mathbf n} p = \partial_{\mathbf n} q = 0$ and $\partial_{\mathbf n} r + \kappa r = 0$ on $\Sigma$, $\mathbf s = \mathbf 0$ on $\Gamma_D \times (0,T)$, and $\big(\mathcal C(\mathcal E(\mathbf s) + \mathcal H) + \alpha_{\mathcal E}\,n(\cdot,\varphi)\,\mathcal C\mathcal W_{,\mathcal E}\big)\mathbf n = \mathbf 0$ on $\Gamma_N \times (0,T)$, where $\mathbf n$ is the outward unit normal. (The system differs from the printed one in two signs and in two boundary conditions. The source prints a plus sign before $f(\varphi)\,g'(\mathcal W_{,\mathcal E}) : \mathcal C\mathcal E^*$ in $\mathcal G$, where its linearised system (4.3b) gives a minus sign, because $\mathcal W_{,\mathcal E}$ contains $-\varphi\,\mathcal C\mathcal E^*$. It prints the last equation of the weak form (4.16) with $-(\mathbf f_2, \boldsymbol\eta)$, against the displacement equation $\mathbf f_2 = \operatorname{div}(\mathcal C(\mathcal E(\mathbf s) + \mathcal H))$ of its (4.15); the derivative of the cost needs the sign above. And in the two elasticity boundary conditions of (4.15) it interchanges $\Sigma_D = \Gamma_D \times (0,T)$ and $\Sigma_N = \Gamma_N \times (0,T)$, and writes $\mathbf f_2$ for the tensor $-\alpha_{\mathcal E}\,n(\cdot,\varphi)\,\mathcal C\mathcal W_{,\mathcal E}$.)

**Theorem.** Under these hypotheses an optimal control exists, the control-to-state map is Fréchet differentiable, and first-order conditions hold with the adjoint variables $(p,q,r,\mathbf s)$ of $\mathbf w^*$ defined above. For an optimal $\mathbf w^* = (w_1^*, w_2^*, w_3^*)$ with state $\varphi$:

- if $\gamma_2, \gamma_4 > 0$, then for a.e. $t$,

$$w_2^*(t) = 0 \iff \int_\Omega k(\varphi(x,t))\,p(x,t)\,dx \le \gamma_4;$$

- if $\gamma_3, \gamma_5 > 0$, then for a.e. $t$,

$$w_3^*(t) = 0 \iff \int_\Omega h(\varphi(x,t))\,r(x,t)\,dx \ge -\gamma_5.$$

**Corollary.** If $\gamma_2 > 0$, there is $\gamma_* > 0$ such that for $\gamma_4 > \gamma_*$ the zero schedule $w_2^* \equiv 0$ is optimal; similarly for $w_3$ when $\gamma_3 > 0$, $\beta > 0$ and $\gamma_5$ is large.

## Expansion

The variational inequality for $w_2^*$ reads $\int_0^T(\gamma_2 w_2^* + \gamma_4\lambda_2 - \int_\Omega k(\varphi)p)(y - w_2^*)\,dt \ge 0$ for all admissible $y$, with $\lambda_2 \in \partial|\cdot|(w_2^*)$. Since $w_2^* \ge 0$, it is the pointwise projection of $\gamma_2^{-1}(\int_\Omega k(\varphi)p - \gamma_4)$ onto $[0,\overline w]$, which vanishes exactly when the sensitivity $\int_\Omega k(\varphi)p$ does not exceed $\gamma_4$; the $L^1$ weight acts as a dose threshold. The corollary follows because the adjoint states are bounded in $L^\infty(0,T;L^2)$ uniformly over admissible controls, so a large enough $\gamma_4$ dominates the sensitivity for all $t$.

## Sources

- Harald Garcke, Kei Fong Lam, Andrea Signori, "Sparse Optimal Control of a Phase Field Tumor Model with Mechanical Effects", SIAM Journal on Control and Optimization 59 (2021), 1555–1580, <https://doi.org/10.1137/20m1372093>. Published version of arXiv:2010.03767, cited next; locators there refer to the arXiv version.
- Harald Garcke, Kei Fong Lam, Andrea Signori, "Sparse optimal control of a phase field tumour model with mechanical effects", arXiv (2020). Theorems 1–3, Theorem 5, adjoint system (4.15) and Theorem 6, Theorem 7, Corollary 5.1. <https://doi.org/10.48550/arXiv.2010.03767>
