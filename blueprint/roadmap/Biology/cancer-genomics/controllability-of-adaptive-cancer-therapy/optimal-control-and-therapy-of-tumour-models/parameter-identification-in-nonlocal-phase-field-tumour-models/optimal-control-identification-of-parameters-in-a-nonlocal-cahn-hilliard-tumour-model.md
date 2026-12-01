# Optimal-control identification of parameters in a nonlocal Cahn–Hilliard tumour model

On a smooth bounded domain $\Omega\subset\mathbb R^d$ ($d=2,3$) and time interval $(0,T)$, let $\varphi$ be the tumour phase field ($\varphi=1$ tumour, $\varphi=-1$ healthy tissue), $\mu$ its chemical potential and $\sigma$ the nutrient concentration, governed by the nonlocal system

$$ \partial_t(\varepsilon\mu+\varphi)-\Delta\mu=(P\sigma-A)f(\varphi),\qquad \mu=\tau\partial_t\varphi+a\varphi-J*\varphi+F'(\varphi)-\chi\sigma,\qquad \partial_t\sigma-\Delta\sigma+B(\sigma-\sigma_S)+C\sigma f(\varphi)=-\eta\Delta\varphi, $$

with homogeneous Neumann conditions and initial data. Here $J$ is an even interaction kernel with $a=J*1$, $F$ a double-well potential (logarithmic or super-quadratic polynomial, on $(-\ell,\ell)$) with $a_*+F''\ge C_0>0$, $f\ge0$ bounded and Lipschitz (later $f\in C^2_b$), $P$ the proliferation rate, $A$ apoptosis, $B,\sigma_S$ nutrient supply, $C$ consumption, $\chi$ chemotaxis and $\eta$ active transport; $\varepsilon\in(0,\varepsilon_0)$ and $\tau\in(0,1)$ are parabolic and viscous regularizations.

**Assumptions.** A1: $A,B,P_{\max},\chi_{\max},\eta_{\max},C_{\max}\ge0$. A2: $f:\mathbb R\to[0,\infty)$ is bounded and Lipschitz. A3: $\sigma_S\in L^\infty(Q)$ with $0\le\sigma_S\le1$ a.e. A4: $F:(-\ell,\ell)\to[0,\infty)$ is of class $C^4$, $\ell\in(0,\infty]$, $F'(0)=0$ and $\lim_{r\to(\pm\ell)^\mp}\big(F'(r)-\chi_{\max}\eta_{\max}r\big)=\pm\infty$. A5: $J\in W^{1,1}_{loc}(\mathbb R^d)$ is even, $a=J*1$, $a_*=\inf_\Omega a\ge0$, $a^*=\sup_{x\in\Omega}\int_\Omega|J(x-y)|\,dy<\infty$, $b^*=\sup_{x\in\Omega}\int_\Omega|\nabla J(x-y)|\,dy<\infty$, and $a_*+F''\ge C_0>0$ on $(-\ell,\ell)$; set $c_a=\max\{a^*-a_*,1\}$. A6: $\varepsilon_0=\min\big\{\tfrac1{4c_a},\ \tfrac1{\max\{1,\,a^*-\min\{a^*,C_0\}\}},\ \tfrac{2C_0}{3(a^*+b^*)^2}\big\}$ (as printed) and $\tau_0=1$. A7: $J\in W^{2,1}(B_R)$ with $R=\operatorname{diam}\Omega$, or $J$ is admissible in the sense of the source's Definition 2.1 (radially symmetric and non-increasing, $C^3$ away from $0$, with monotonicity and third-derivative conditions near $0$). Initial data (2.13): $\varphi_0\in H^2(\Omega)$, $\mu_0,\sigma_0\in H^1(\Omega)\cap L^\infty(\Omega)$ and $\|\varphi_0\|_{L^\infty}\le r_0$ for some $r_0\in(0,\ell)$. A8 (used in the limits below): $|F''(r)|\le C_F(1+r^2)$ and $F(r)\ge c_Fr^4-C_F$ for all $r\in\mathbb R$, with positive constants $c_F$, $C_F$ (so $\ell=\infty$; this excludes the logarithmic potential). The unknown parameters $(P,\chi,\eta,C)$ range over the box $\mathcal U_{ad}=[0,P_{\max}]\times[0,\chi_{\max}]\times[0,\eta_{\max}]\times[0,C_{\max}]$ and are fitted by minimizing the tracking functional

$$ \mathcal J=\frac{\beta_\Omega}2\|\varphi(T)-\varphi_\Omega\|_{L^2(\Omega)}^2+\frac{\beta_Q}2\|\varphi-\varphi_Q\|_{L^2(Q)}^2+\frac{\alpha_P}2|P-P_*|^2+\frac{\alpha_\chi}2|\chi-\chi_*|^2+\frac{\alpha_\eta}2|\eta-\eta_*|^2+\frac{\alpha_C}2|C-C_*|^2 $$

with targets $\varphi_\Omega\in L^2(\Omega)$, $\varphi_Q\in L^2(Q)$, nonnegative weights not all zero and prior values $P_*,\chi_*,\eta_*,C_*\ge0$.

**Theorem.** For $\varepsilon\in(0,\varepsilon_0)$ and $\tau\in(0,1)$, under A1–A7 and (2.13) (and $f\in C^2_b(\mathbb R)$ for the last two items):

- the identification problem has a minimizer;
- the control-to-state map $(P,\chi,\eta,C)\mapsto(\varphi,\mu,\sigma)$ is Fréchet differentiable, its derivative being the solution of the linearized system;
- every optimal $(\bar P,\bar\chi,\bar\eta,\bar C)$ with state $(\bar\varphi,\bar\mu,\bar\sigma)$ and adjoint state $(p,q,r)$ satisfies the variational inequality

$$ \int_Q(P-\bar P)\bar\sigma f(\bar\varphi)p+\int_Q(\chi-\bar\chi)\bar\sigma q-\int_Q(\eta-\bar\eta)\Delta\bar\varphi\,r-\int_Q(C-\bar C)\bar\sigma f(\bar\varphi)r+\alpha_P(\bar P-P_*)(P-\bar P)+\alpha_\chi(\bar\chi-\chi_*)(\chi-\bar\chi)+\alpha_\eta(\bar\eta-\eta_*)(\eta-\bar\eta)+\alpha_C(\bar C-C_*)(C-\bar C)\ge0 $$

for all $(P,\chi,\eta,C)\in\mathcal U_{ad}$, where $(p,q,r)$ is the unique solution of the backward adjoint system (3.70)–(3.74)

$$-\partial_t(p+\tau q)+aq-J*q+\bar\eta\Delta r+F''(\bar\varphi)q+\bar C\bar\sigma f'(\bar\varphi)r-(\bar P\bar\sigma-A)f'(\bar\varphi)p=\beta_Q(\bar\varphi-\varphi_Q),$$

$$-\varepsilon\partial_tp-\Delta p-q=0,\qquad -\partial_tr-\Delta r+(B+\bar Cf(\bar\varphi))r-\bar Pf(\bar\varphi)p-\bar\chi q=0,$$

with $\partial_np=\partial_nr=0$ on $\partial\Omega$, $\varepsilon p(T)=0$, $(p+\tau q)(T)=\beta_\Omega(\bar\varphi(T)-\varphi_\Omega)$ and $r(T)=0$.

Moreover, the identification problems are stable under removing the regularizations, in three regimes, each with the source's convergence assumptions on the initial data: (i) $\varepsilon\to0$ with $\tau$ fixed, under A8 and $\eta_{\max}=\alpha_\eta=0$ (so $\eta=0$); (ii) $\tau\to0$ with $\varepsilon$ fixed, under $\beta_\Omega=0$ and the smallness conditions $\chi_{\max}<\sqrt{c_a}$, $(\chi_{\max}+\eta_{\max}+4c_a\chi_{\max})^2<8c_aC_0$ and $\eta_{\max}^2+\chi_{\max}^2<\tfrac49C_0$, with A8 needed only for the first-order condition; (iii) $(\varepsilon,\tau)\to(0,0)$, under A8, $\eta_{\max}=\alpha_\eta=0$ (the source prints "$\alpha_{\max}=0$" here, evidently $\alpha_\eta$ as in (i)), $\beta_\Omega\varphi_\Omega\in H^1(\Omega)$ and the smallness conditions of (ii). In each regime the limiting problem has a minimizer; every optimal control $\bar{\mathbf u}=(\bar P,\bar\chi,\bar\eta,\bar C)$ of the limiting problem, with state $\bar\varphi$, is the limit of optimal controls of the adapted problems $(CP)^{ad}_{\varepsilon,\tau}$, which minimize over $\mathcal U_{ad}$, subject to the regularized state system, the functional $\mathcal J+\tfrac12|\mathbf u-\bar{\mathbf u}|^2$, augmented by $\tfrac12\|\varphi-\bar\varphi\|^2_{L^2(Q)}$ in regime (ii) and by $(\varepsilon\mu(T),\beta_\Omega(\varphi(T)-\varphi_\Omega))_{L^2(\Omega)}$ in regime (iii), with convergence of the corresponding states; and the first-order condition passes to the limit, with the adjoint system taken at $\varepsilon=0$, $\tau=0$, or both.

## Expansion

Existence follows from compactness of the finite-dimensional control box together with continuous dependence of strong solutions on the parameters, which rests on the separation property $\sup_t\|\varphi(t)\|_\infty\le r^*<\ell$ keeping $F$ and its derivatives bounded along trajectories. Differentiability comes from well-posedness of the linearized system and an estimate of the second-order remainder. Introducing the adjoint backward system turns the derivative of $\mathcal J$ in a direction $h$ into explicit integrals against $(p,q,r)$, giving the stated inequality. The asymptotic results use the adapted-functional technique: add $\tfrac12|u-\bar u_0|^2$ penalties towards a fixed optimal control of the limit problem, derive estimates on states and adjoints uniform in $\varepsilon$ or $\tau$, and pass to the limit in state, adjoint and optimality systems.

## Sources

- E. Rocca, L. Scarpa and A. Signori, "Parameter identification for nonlocal phase field models for tumor growth via optimal control and asymptotic analysis", arXiv:2009.11159 (2020), <https://doi.org/10.48550/arXiv.2009.11159>. Theorem 3.1 (existence of a minimizer), Theorem 3.3 (Fréchet differentiability), Theorem 3.6 (first-order optimality conditions), Theorems 4.1, 4.4 and 4.6 ($\varepsilon\to0$), Theorems 4.7 and 4.10 ($\tau\to0$) and the subsection on $(\overline{CP})$ for $(\varepsilon,\tau)\to(0,0)$; the state system and cost functional are in Section 1 and the assumptions in Section 2. Published version: Mathematical Models and Methods in Applied Sciences 31 (2021) 2643–2694, <https://doi.org/10.1142/s0218202521500585>.
