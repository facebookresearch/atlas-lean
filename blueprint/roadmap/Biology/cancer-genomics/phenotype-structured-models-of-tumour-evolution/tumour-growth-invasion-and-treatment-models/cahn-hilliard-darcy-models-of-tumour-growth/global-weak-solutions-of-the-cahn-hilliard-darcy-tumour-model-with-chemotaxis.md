# Global weak solutions of the Cahn–Hilliard–Darcy tumour model with chemotaxis

**Model.** In a bounded domain $\Omega \subset \mathbb R^d$ ($d = 2,3$, $C^3$ boundary), tumour and healthy cells form an inertia-less mixture with order parameter $\varphi \in [-1,1]$ ($\varphi = 1$ tumour, $\varphi = -1$ healthy tissue), chemical potential $\mu$, nutrient concentration $\sigma$, volume-averaged velocity $\boldsymbol v$ and pressure $p$:

$$\operatorname{div}\boldsymbol v = \Gamma_{\boldsymbol v}, \qquad \boldsymbol v = -K\big(\nabla p - (\mu + \chi\sigma)\nabla\varphi\big),$$

$$\partial_t\varphi + \operatorname{div}(\varphi\boldsymbol v) = \operatorname{div}\big(m(\varphi)\nabla\mu\big) + \Gamma_\varphi, \qquad \mu = A\Psi'(\varphi) - B\Delta\varphi - \chi\sigma,$$

$$\partial_t\sigma + \operatorname{div}(\sigma\boldsymbol v) = \operatorname{div}\big(n(\varphi)(D\nabla\sigma - \chi\nabla\varphi)\big) - \mathcal S,$$

with permeability $K$, chemotaxis/active-transport coefficient $\chi$, mobilities $m, n$, a double-well potential $\Psi$, mass sources $\Gamma_{\boldsymbol v}, \Gamma_\varphi$ (proliferation, apoptosis) and nutrient consumption $\mathcal S$, in $Q=\Omega\times(0,T)$. The boundary and initial conditions are, on $\Sigma=\partial\Omega\times(0,T)$ with outer normal $\boldsymbol n$,

$$\partial_{\boldsymbol n}\varphi=\partial_{\boldsymbol n}\mu=0,\qquad \boldsymbol v\cdot\boldsymbol n=\partial_{\boldsymbol n}p=0,\qquad n(\varphi)D\,\partial_{\boldsymbol n}\sigma=b(\sigma_\infty-\sigma)\quad\text{on }\Sigma,\qquad \varphi(0)=\varphi_0,\ \sigma(0)=\sigma_0\quad\text{in }\Omega,$$

with a constant $b>0$; the pressure is normalized to have zero mean. The nutrient couples to the tumour through fluxes, sources and Darcy's law. Write $L^2_0=\{f\in L^2(\Omega):\int_\Omega f=0\}$.

**Assumptions (the source's Assumption 2.1).**

- (A1) $A,B,K,D,\chi,b$ are positive constants.
- (A2) $m,n$ are continuous on $\mathbb R$ with $m_0\le m\le m_1$ and $n_0\le n\le n_1$ for positive constants $m_0,m_1,n_0,n_1$.
- (A3) $\Gamma_\varphi=\Lambda_\varphi(\varphi,\sigma)-\Theta_\varphi(\varphi,\sigma)\mu$ and $\mathcal S=\Lambda_S(\varphi,\sigma)-\Theta_S(\varphi,\sigma)\mu$, where $\Theta_\varphi,\Theta_S:\mathbb R^2\to\mathbb R$ are continuous and bounded with $\Theta_\varphi\ge0$, $\Lambda_\varphi,\Lambda_S$ are continuous, and $|\Theta_i|\le R_0$, $|\Lambda_i(\varphi,\sigma)|\le R_0(1+|\varphi|+|\sigma|)$ for $i\in\{\varphi,S\}$.
- (A4) $\Gamma_{\boldsymbol v}\in L^4(0,T;L^2_0)$ is prescribed (mean zero, as $\boldsymbol v\cdot\boldsymbol n=0$ forces).
- (A5) $\Psi\in C^2(\mathbb R)$ is non-negative with $\Psi(t)\ge R_1|t|^2-R_2$, and either (1) $\Psi(t)\le R_3(1+|t|^2)$, $|\Psi'(t)|\le R_4(1+|t|)$, $|\Psi''(t)|\le R_4$, or (2) $R_0\ge\Theta_\varphi\ge R_5>0$ and $|\Psi''(t)|\le R_6(1+|t|^q)$ for some $q\in[0,4)$; moreover $A>2\chi^2/(DR_1)$.
- (A6) $\sigma_\infty\in L^2(0,T;L^2(\partial\Omega))$, $\sigma_0\in L^2$, $\varphi_0\in H^1$.

Here $R_0,\dots,R_6$ are positive constants.

**Theorem (existence, $d=3$).** Let $\Omega\subset\mathbb R^3$ be bounded with $C^3$ boundary and assume (A1)–(A6). Then there is a weak solution $(\varphi,\mu,\sigma,\boldsymbol v,p)$ of the system with these boundary and initial conditions (the source's Definition 2.1: the equations hold in the weak form against $H^1$, $W^{1,5}$ and $L^2$ test functions for a.e. $t$, $\varphi(0)=\varphi_0$, and $\sigma(0)=\sigma_0$ in $(H^1)^*$) with

$$\varphi \in L^\infty(H^1)\cap L^2(H^3)\cap W^{1,8/5}\big((H^1)^*\big), \quad \sigma \in L^\infty(L^2)\cap L^2(H^1)\cap W^{1,5/4}\big((W^{1,5})^*\big), \quad \mu \in L^2(H^1),$$

$$p \in L^{8/5}(H^1\cap L^2_0)\cap L^{8/7}(H^2), \qquad \boldsymbol v \in L^2(\boldsymbol L^2)\cap L^{8/7}(\boldsymbol H^1),$$

all on $(0,T)$, and it satisfies the estimate

$$\begin{aligned}&\|\varphi\|_{L^\infty(H^1)\cap L^2(H^3)\cap W^{1,8/5}((H^1)^*)}+\|\sigma\|_{L^\infty(L^2)\cap W^{1,5/4}((W^{1,5})^*)\cap L^2(H^1)}+\|\mu\|_{L^2(H^1)}+b^{1/2}\|\sigma\|_{L^2(L^2(\partial\Omega))}\\&\quad+\|p\|_{L^{8/5}(H^1)\cap L^{8/7}(H^2)}+K^{-1/2}\Big(\|\boldsymbol v\|_{L^2(\boldsymbol L^2)\cap L^{8/7}(\boldsymbol H^1)}+\|\operatorname{div}(\varphi\boldsymbol v)\|_{L^{8/5}((H^1)^*)}+\|\operatorname{div}(\sigma\boldsymbol v)\|_{L^{5/4}((W^{1,5})^*)}\Big)\le C,\end{aligned}$$

where $C$ does not depend on the solution, is uniformly bounded for $b,\chi\in(0,1]$, and is also uniformly bounded for $K\in(0,1]$ when $\Gamma_{\boldsymbol v}=0$.

**Theorem (existence, $d=2$).** Let $\Omega\subset\mathbb R^2$ be bounded with $C^3$ boundary and assume (A1)–(A6). Then there is a quintuple $(\varphi,\mu,\sigma,\boldsymbol v,p)$ with

$$\varphi\in L^\infty(H^1)\cap L^2(H^3)\cap W^{1,w}\big((H^1)^*\big),\quad \mu\in L^2(H^1),\quad \sigma\in L^2(H^1)\cap L^\infty(L^2)\cap W^{1,r}\big((H^1)^*\big),$$

$$p\in L^k(H^1\cap L^2_0)\cap L^q(H^2),\qquad \boldsymbol v\in L^2(\boldsymbol L^2)\cap L^q(\boldsymbol H^1),$$

for $1\le k<2$, $1\le q<4/3$, $1<r<8/7$ and $4/3\le w<2$, solving the same weak formulation except that the nutrient equation is tested with $H^1$ functions, attaining the initial conditions as in three dimensions, and satisfying the analogue of the three-dimensional estimate.

**Theorem (singular limits).** (i) *Vanishing permeability:* if $\Gamma_{\boldsymbol v} = 0$, then as $b,K \to 0$ the velocity tends to $0$ strongly in $L^2(\boldsymbol L^2)\cap L^{8/7}(\boldsymbol H^1)$ and the remaining variables converge to a weak solution of the Cahn–Hilliard–nutrient system without convection. (ii) *Vanishing chemotaxis:* as $b,\chi \to 0$, solutions converge to a weak solution of the Cahn–Hilliard–Darcy system without chemotaxis and active transport.

## Expansion

The proof uses a Galerkin approximation and the energy

$$\int_\Omega A\Psi(\varphi) + \tfrac B2|\nabla\varphi|^2 + \tfrac D2|\sigma|^2 + \chi\sigma(1-\varphi)\,dx,$$

whose dissipation controls $\nabla\mu$, $\nabla\sigma$ and $K^{-1}|\boldsymbol v|^2$. The Darcy coupling only gives $\boldsymbol v \in L^2(\boldsymbol L^2)$, so the convective terms $\operatorname{div}(\varphi\boldsymbol v)$ and $\operatorname{div}(\sigma\boldsymbol v)$ have weaker time regularity than in Cahn–Hilliard–reaction–diffusion systems; elliptic regularity for the pressure equation recovers the $H^1$ velocity bound, and the uniformity of the estimates in $K$ and $\chi$ yields the singular limits.

## Sources

- Harald Garcke and Kei Fong Lam, "Global weak solutions and asymptotic limits of a Cahn--Hilliard--Darcy system modelling tumour growth", arXiv:1608.08758 (2016), system (1.1) with boundary and initial conditions (1.2a)–(1.2d), Assumption 2.1, Definition 2.1, Theorem 2.1 (existence in 3D with (2.13) and the estimate (2.14)), Theorem 2.2 (existence in 2D), Theorem 2.3 (vanishing permeability), Theorem 2.4 (vanishing chemotaxis), <https://doi.org/10.48550/arXiv.1608.08758>.
