# Optimal nutrient supply in a viscous Cahn–Hilliard–Keller–Segel tumour model

**State system.** On a smooth bounded connected $\Omega\subset\mathbb R^2$ (the source's separation argument is two-dimensional; it says the property cannot be established in dimension three), $Q=\Omega\times(0,T)$, the tumour phase field $\phi\in(-1,1)$, chemical potential $\mu$ and nutrient $\sigma\ge0$ satisfy, with homogeneous Neumann conditions,

$$\begin{aligned} \partial_t\phi-\Delta\mu+m\phi&=\gamma(\phi,\sigma),\\ \tau\partial_t\phi-\Delta\phi+F'(\phi)-\sigma&=\mu,\\ \partial_t\sigma-\Delta\sigma+\nabla\cdot(\sigma\nabla\phi)&=\sigma-\sigma^2+u, \end{aligned}$$

where $\tau,m>0$, the source $\gamma\in C^2$ is bounded with bounded derivatives and $\sup|\gamma|<m$, and $F$ is the logarithmic double well

$$F(s)=(1+s)\ln(1+s)+(1-s)\ln(1-s)-c_0s^2\quad(|s|\le1),\qquad c_0>1 .$$

The nutrient equation couples logistic nutrient dynamics with a Keller–Segel cross-diffusion term driven by the phase field; the distributed control $u\ge0$ is a nutrient supply.

**Theorem (well-posedness, separation, stability).** For initial data $\phi_0\in H^3(\Omega)$ with $\partial_n\phi_0=0$ on $\partial\Omega$ and $\|\phi_0\|_\infty<1$, and $\sigma_0\in H^1(\Omega)\cap L^\infty(\Omega)$ with $\sigma_0\ge0$ (the source's (2.6)–(2.7)), and $u\in L^\infty(Q)$ with $u\ge0$ a.e. in $Q$ and $\|u\|_\infty\le M$, there is a unique solution with $\phi\in W^{1,\infty}(0,T;H^1)\cap H^1(0,T;H^2)\cap L^\infty(0,T;H^3)$, $\mu\in L^\infty(0,T;H^2)$, $\sigma\in H^1(0,T;L^2)\cap C^0([0,T];H^1)\cap L^2(0,T;H^2)\cap L^\infty(Q)$, $\sigma\ge0$, satisfying bounds independent of $u$ and the **separation property**

$$|\phi|\le1-\delta_0\quad\text{a.e. in }Q$$

for some $\delta_0\in(0,1)$ depending only on the data and $M$. Solutions depend Lipschitz-continuously on the control: with $H=L^2(\Omega)$, $V=H^1(\Omega)$ and $W=\{v\in H^2(\Omega):\partial_nv=0\text{ on }\partial\Omega\}$, for nonnegative controls with $\|u_i\|_\infty\le M$,

$$\|\phi_1-\phi_2\|_{H^1(0,T;H)\cap L^\infty(0,T;V)\cap L^2(0,T;W)}+\|\mu_1-\mu_2\|_{L^2(0,T;W)}+\|\sigma_1-\sigma_2\|_{L^\infty(0,T;H)\cap L^2(0,T;V)}\le K_2\|u_1-u_2\|_{L^2(Q)}$$

(the source's (2.17)), with $K_2$ depending only on the structure, $\Omega$, $T$, the initial data and $M$.

The source states these results for every $u\in L^\infty(Q)$ with $\|u\|_\infty\le M$. The condition $u\ge0$ cannot be dropped: if $\sigma_0=0$ and $u=-1$, the nutrient equation gives $\frac{d}{dt}\int_\Omega\sigma=\int_\Omega(\sigma-\sigma^2)-|\Omega|$, so $\int_\Omega\sigma$ becomes negative at once, and there is no solution with $\sigma\ge0$.

**Control problem.** Minimize

$$\mathcal J=\frac{\alpha_1}2\int_Q|\phi-\phi_Q|^2+\frac{\alpha_2}2\int_\Omega|\phi(T)-\phi_\Omega|^2+\frac{\alpha_3}2\int_Q|\sigma-\sigma_Q|^2+\frac{\alpha_4}2\int_\Omega|\sigma(T)-\sigma_\Omega|^2+\frac{\alpha_5}2\int_Q|u|^2$$

over $\mathcal U_{ad}=\{u\in L^\infty(Q):u_{\min}\le u\le u_{\max}\text{ a.e. in }Q\}$, where $u_{\min},u_{\max}\in L^\infty(Q)$ with $0\le u_{\min}\le u_{\max}$ a.e. in $Q$ (the source's (2.22) and the sign needed above; $\mathcal U_{ad}$ is then nonempty and bounded in $L^\infty(Q)$, and all its elements are nonnegative), $\alpha_i\ge0$, and targets $\phi_Q,\sigma_Q\in L^2(Q)$, $\phi_\Omega,\sigma_\Omega\in L^2(\Omega)$.

**Theorem (existence and first-order conditions).** An optimal control $u^*$ exists. The control-to-state map $\mathcal S:u\mapsto(\phi,\mu,\sigma)$ on nonnegative controls is differentiable along feasible perturbations: for $u\ge0$ and $h\in L^\infty(Q)$ with $u+h\ge0$, the difference $\mathcal S(u+h)-\mathcal S(u)$ equals the solution of the linearized system in the direction $h$ up to an error $o(\|h\|_\infty)$ in the norm of $\mathcal Y=\big(H^1(0,T;H)\cap L^\infty(0,T;V)\big)\times L^2(0,T;V)\times\big(H^1(0,T;V^*)\cap L^\infty(0,T;H)\cap L^2(0,T;V)\big)$, the source's (4.1). The adjoint system has a unique solution $(p,q,r)$, and the optimality condition below holds. With $\lambda_1=\gamma_\phi(\phi^*,\sigma^*)$, $\lambda_2=\gamma_\sigma(\phi^*,\sigma^*)$ and $\lambda=F''(\phi^*)$, the adjoint system is the backward problem (the source's (4.23)-(4.26), written in strong form with homogeneous Neumann conditions)

$$\begin{aligned} -\partial_t(p+\tau q)-\Delta q+(m-\lambda_1)p+\lambda q+\nabla\cdot(\sigma^*\nabla r)&=\alpha_1(\phi^*-\phi_Q),\\ -\Delta p&=q,\\ -\partial_tr-\Delta r-\lambda_2p-q+(2\sigma^*-1)r-\nabla\phi^*\cdot\nabla r&=\alpha_3(\sigma^*-\sigma_Q),\\ (p+\tau q)(T)=\alpha_2(\phi^*(T)-\phi_\Omega),\qquad r(T)&=\alpha_4(\sigma^*(T)-\sigma_\Omega). \end{aligned}$$

The source's (4.21) prints the data as $g_2:=\alpha_2(\sigma^*-\varsigma^Q)$ and $g_3:=\alpha_3(\phi^*(T)-\phi^\Omega)$; in its cost (2.18) $\alpha_2$ weights $\phi(T)$ and $\alpha_3$ weights $\sigma$, so the weights are swapped there, and the page uses $\alpha_3$ for the $\sigma$ source term and $\alpha_2$ for the terminal value of $p+\tau q$. The optimality condition is

$$\int_Q\big(r+\alpha_5u^*\big)(u-u^*)\ge0\qquad\forall\,u\in\mathcal U_{ad};$$

if $\alpha_5>0$, $u^*$ is the $L^2(Q)$ projection of $-r/\alpha_5$ onto $\mathcal U_{ad}$, i.e. $u^*=\max\{u_{\min},\min\{u_{\max},-r/\alpha_5\}\}$.

## Expansion

The viscous term $\tau\partial_t\phi$ and the mass term $m\phi$ with $\sup|\gamma|<m$ give uniform $L^\infty$ bounds on $\mu$; combined with the logarithmic singularity this keeps $\phi$ strictly inside $(-1,1)$, so $F'(\phi)$ and its derivatives are bounded along solutions. That makes the cross-diffusion term $\nabla\cdot(\sigma\nabla\phi)$ manageable: $\nabla\phi$ is bounded in $L^\infty(0,T;H^2)$, and for $u\ge0$ a maximum-principle argument keeps $\sigma$ nonnegative and bounded. Existence of an optimal control is the direct method with weak-star compactness of $\mathcal U_{ad}$; the adjoint system is solved after the change of unknowns $z=p+\tau q$, and the variational inequality follows from the chain rule for the reduced cost along the feasible directions $u-u^*$.

## Sources

- Gianni Gilardi, Andrea Signori, Jürgen Sprekels, "Nutrient control for a viscous Cahn–Hilliard–Keller–Segel model with logistic source describing tumor growth", Discrete and Continuous Dynamical Systems - S 16 (2023), 3552–3572, <https://doi.org/10.3934/dcdss.2023123>. Published version of arXiv:2309.09052, cited next; locators there refer to the arXiv version.
- Gianni Gilardi, Andrea Signori, Jürgen Sprekels, "Nutrient control for a viscous Cahn–Hilliard–Keller–Segel model with logistic source describing tumor growth", arXiv:2309.09052 (2023): structural assumptions and Theorems on well-posedness and continuous dependence (Section 2), existence of an optimal control, Fréchet differentiability, adjoint well-posedness and the first-order optimality condition (Section 4). <https://doi.org/10.48550/arXiv.2309.09052>
