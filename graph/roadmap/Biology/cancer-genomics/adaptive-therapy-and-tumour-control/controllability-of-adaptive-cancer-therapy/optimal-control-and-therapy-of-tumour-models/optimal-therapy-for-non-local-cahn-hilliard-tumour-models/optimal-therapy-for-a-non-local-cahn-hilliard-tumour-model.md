# Optimal therapy for a non-local Cahn-Hilliard tumour model via maximal regularity

**Model.** On a bounded domain $\Omega\subset\mathbb{R}^N$, $N\in\{2,3\}$, with boundary of class $C^2$, over $Q_T=\Omega\times(0,T)$, let $\phi$ be the tumour phase variable ($\phi=1$ tumour, $\phi=-1$ healthy tissue), $\mu$ its chemical potential and $\sigma$ the nutrient concentration. The non-local Cahn-Hilliard-reaction-diffusion system with therapies is

$$\partial_t\phi-\Delta\mu=P(\phi)(\sigma-\mu)-h(\phi)\,u,\qquad \mu=AF'(\phi)+Ba\,\phi-BJ*\phi,\qquad \partial_t\sigma-\Delta\sigma=-P(\phi)(\sigma-\mu)+v,$$

with homogeneous Neumann conditions $\partial_n\mu=\partial_n\sigma=0$ and initial data $\phi_0,\sigma_0$. Here $F$ is a regular double-well potential, $J$ a symmetric interaction kernel with $a=J*1$ (non-local cell-cell adhesion), $P\ge0$ a proliferation function, $h$ a bounded nonnegative function with $u$ a cytotoxic drug or radiotherapy control, and $v$ a nutrient supply control. (A chemotaxis coupling $\chi$ is also allowed for the local well-posedness.)

**Assumptions.** A1: $A,B>0$, $\chi\ge0$. A2: $J\in W^{1,1}_{loc}(\mathbb R^N)$ is even, $a=J*1\ge0$ a.e. in $\Omega$, and $a^*=\sup_{x\in\Omega}\int_\Omega|J(x-y)|\,dy<\infty$, $b^*=\sup_{x\in\Omega}\int_\Omega|\nabla J(x-y)|\,dy<\infty$. A3: $F\in C^2(\mathbb R)$ and $AF''(s)+Ba(x)\ge c_0$ for all $s$ and a.e. $x$, for some $c_0>\chi^2\ge0$. A4: $F(s)\ge c_2|s|^2-c_1$ with $c_1\in\mathbb R$, $c_2>\chi^2/A$. A5: $|F'(s)|^z\le c_3F(s)+c_4$ for some $z\in(1,2]$, $c_3>0$, $c_4\ge0$. A6: $P\in C^0(\mathbb R)$ with $0\le P(s)\le c_5(1+|s|^q)$, $c_5>0$, $q\in[1,4/3]$. A7: $h\in C^0(\mathbb R)\cap L^\infty(\mathbb R)$. B1: $J\in W^{2,1}_{loc}(\mathbb R^N)$, or $J$ is admissible in the sense of the source's Definition 3.6 (radially symmetric and non-increasing, $C^3$ on $\mathbb R^N\setminus\{0\}$, with $\tilde J''(r)$ and $\tilde J'(r)/r$ monotone near $0$ and $|D^3J(x)|\le C_N|x|^{-N-1}$). B2: $F\in C^4(\mathbb R)$. B3: $P\in C^1(\mathbb R)$. B4: $h\in C^1(\mathbb R)$. B7: $P\in L^\infty(\mathbb R)$. For $p\in(N+2,\infty)$, $\rho\in\big(\tfrac12+\tfrac{N+2}{2p},1\big]$ and $s=2(\rho-\tfrac1p)>1+\tfrac Np$, the space of compatible initial data (Definition 3.4) is $M^{s,p}=\{(\phi_0,\sigma_0)\in(W^{s,p}(\Omega))^2:\ \partial_n(AF'(\phi_0)+Ba\phi_0-BJ*\phi_0-\chi\sigma_0)=0,\ \partial_n(\sigma_0-\chi\phi_0)=0\text{ on }\partial\Omega\}$, which is the source's condition $\mathcal B(x,\psi_0)=0$ written out.

**Theorem (well-posedness).**

1. (Theorem 3.10, under A1–A7, B1–B4 and controls $u,v\in L^\infty(Q_T)$) For $p$, $\rho$, $s$ as above and $(\phi_0,\sigma_0)\in M^{s,p}$, the system has a unique maximal regular solution in weighted $L^p$ maximal-regularity classes, which either exists on $[0,T]$ or blows up in $(W^{s,p}(\Omega))^2$ at its maximal time.
2. Without chemotaxis, if moreover $P$ is bounded (B7), then under A8–A9 (A8: $u\in L^\infty(Q_T)$ and $v\in L^2(0,T;H^1(\Omega)^*)$; A9: $\phi_0\in L^2(\Omega)$ with $F(\phi_0)\in L^1(\Omega)$, and $\sigma_0\in L^2(\Omega)$), for bounded initial data $\phi_0,\sigma_0\in L^\infty(\Omega)$ and bounded controls $u,v\in L^\infty(Q_T)$, weak solutions are uniformly bounded (Alikakos-Moser iteration) and Hölder continuous (Propositions 4.1, 4.4 and 4.5, under A1–A9 and B7), and for $\rho=1$ and $(\phi_0,\sigma_0)\in M^{2-2/p,p}$ the maximal solution is global (Theorem 4.7, under A1–A7 and B1–B7).
3. (Theorems 4.8 and 4.11, without chemotaxis, under A1–A7, B1–B5 and B7, in particular $u,v\in L^\infty(Q_T)$) If $\phi_0,\sigma_0\in H^2(\Omega)$ satisfy the compatibility conditions $\partial_n(AF'(\phi_0)+Ba\phi_0-BJ*\phi_0)=0$ and $\partial_n\sigma_0=0$, there is a unique solution with

$$\phi,\mu,\sigma\in W^{1,6}(0,T;L^6(\Omega))\cap C^0([0,T];W^{1,6}(\Omega))\cap L^6(0,T;W^{2,6}(\Omega)),$$

bounded in this norm by a constant depending only on the data. For two such sets of data $(u_k,v_k,\phi_{0,k},\sigma_{0,k})$, $k=1,2$, the solutions satisfy $\|\phi_1-\phi_2\|_{\mathcal Y_0}+\|\mu_1-\mu_2\|_{\mathcal Y_1}+\|\sigma_1-\sigma_2\|_{\mathcal Y_1}\le K\big(\|u_1-u_2\|_{L^2(Q_T)}+\|v_1-v_2\|_{L^2(Q_T)}+\|\phi_{0,1}-\phi_{0,2}\|_{H^1(\Omega)}+\|\sigma_{0,1}-\sigma_{0,2}\|_{H^1(\Omega)}\big)$, where $\mathcal Y_0=H^1(0,T;L^2(\Omega))\cap L^\infty(0,T;H^1(\Omega))\cap L^2(0,T;H^2(\Omega))$, $\mathcal Y_1$ is $\mathcal Y_0$ with $H^2(\Omega)$ replaced by $\{w\in H^2(\Omega):\partial_nw=0\}$, and $K$ depends on the norms of the data but not on their difference (Theorem 4.11); so the control-to-state map is locally Lipschitz from $L^\infty(Q_T)^2$ into these spaces.

**Theorem (optimal control).** For the tracking-type cost

$$\mathcal{J}=\frac{\alpha_\Omega}{2}\|\phi(T)-\phi_\Omega\|^2_{L^2(\Omega)}+\frac{\alpha_Q}{2}\|\phi-\phi_Q\|^2_{L^2(Q_T)}+\frac{\beta_\Omega}{2}\|\sigma(T)-\sigma_\Omega\|^2_{L^2(\Omega)}+\frac{\beta_Q}{2}\|\sigma-\sigma_Q\|^2_{L^2(Q_T)}+\frac{\alpha_u}{2}\|u\|^2_{L^2(Q_T)}+\frac{\beta_v}{2}\|v\|^2_{L^2(Q_T)}$$

over box constraints $u_{\min}\le u\le u_{\max}$, $v_{\min}\le v\le v_{\max}$ with $u_{\min},u_{\max},v_{\min},v_{\max}\in L^\infty(Q_T)$ (C3), targets $\phi_\Omega,\sigma_\Omega\in L^2(\Omega)$, $\phi_Q,\sigma_Q\in L^2(Q_T)$ (C2), and nonnegative weights not all zero (C1; the source prints its list as $\alpha_\Omega,\alpha_Q,\beta_\Omega,\beta_Q,\beta_u$, read here as all six weights of $\mathcal J$), and under A1–A7, B1–B2, (C4) $P,h\in C^2(\mathbb R)\cap L^\infty(\mathbb R)$ and (C5) $\phi_0,\sigma_0\in H^2(\Omega)$ with $\partial_n(AF'(\phi_0)+Ba\phi_0-BJ*\phi_0)=\partial_n\sigma_0=0$ on $\partial\Omega$, an optimal therapy $(\bar u,\bar v)$ exists. The control-to-state map $\mathcal S$ is Fréchet differentiable (Theorem 5.5) from an open set $\mathcal U_R\times\mathcal V_R\subseteq L^\infty(Q_T)^2$ containing the admissible controls into $\mathcal W=\big(H^1(0,T;H^1(\Omega)^*)\cap C^0([0,T];L^2(\Omega))\cap L^2(0,T;H^1(\Omega))\big)\times\big(L^\infty(0,T;L^2(\Omega))\cap L^2(0,T;H^1(\Omega))\big)\times\big(H^1(0,T;H^1(\Omega)^*)\cap C^0([0,T];L^2(\Omega))\cap L^2(0,T;H^1(\Omega))\big)$, with remainder $o(\|(h,k)\|_{L^2(Q_T)^2})$ in $\mathcal W$ and derivative given by the linearized system, and, with $(\bar\phi,\bar\mu,\bar\sigma)$ the optimal state, $(\bar u,\bar v)$ satisfies

$$\int_{Q_T}\big(-h(\bar\phi)p+\alpha_u\bar u\big)(u-\bar u)\,dx\,dt+\int_{Q_T}\big(r+\beta_v\bar v\big)(v-\bar v)\,dx\,dt\ge0\quad\text{for all admissible }(u,v),$$

where $(p,q,r)$ is the unique weak solution of the backward adjoint system (5.23)–(5.27)

$$-\partial_tp+AF''(\bar\phi)q+Baq-BJ*q-P'(\bar\phi)(\bar\sigma-\bar\mu)(p-r)+ph'(\bar\phi)\bar u=\alpha_Q(\bar\phi-\phi_Q),\qquad -q-\Delta p+P(\bar\phi)(p-r)=0,$$

$$-\partial_tr-\Delta r-P(\bar\phi)(p-r)=\beta_Q(\bar\sigma-\sigma_Q),\qquad \partial_np=\partial_nr=0,\qquad p(T)=\alpha_\Omega(\bar\phi(T)-\phi_\Omega),\quad r(T)=\beta_\Omega(\bar\sigma(T)-\sigma_\Omega).$$

When $\alpha_u,\beta_v>0$ this variational inequality reduces to a pointwise projection of the adjoint-weighted gradient onto the admissible box.

## Expansion

1. The system is rewritten as a quasilinear parabolic problem for $(\phi,\sigma)$ with inhomogeneous Robin-type boundary conditions; Meyries-Schnaubelt maximal regularity in time-weighted $L^p$ spaces gives local existence and uniqueness of regular solutions.
2. Energy estimates plus Alikakos-Moser iteration give $L^\infty$ bounds on weak solutions, and parabolic Hölder regularity then rules out blow-up, so the maximal solution is global.
3. The direct method with the $W^{1,6}$-$W^{2,6}$ bounds gives an optimal control; linearizing around the optimal state and introducing adjoint variables yields the optimality system.

## Sources

- M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn-Hilliard tumour growth model*, arXiv:2402.04204 (Theorem 3.10, Theorems 4.7, 4.8 and 4.11, Theorems 5.2, 5.5, 5.7 and 5.9). <https://doi.org/10.48550/arXiv.2402.04204> Published version: Journal of Differential Equations 410 (2024) 382–448, <https://doi.org/10.1016/j.jde.2024.07.036>.
