# First-order optimality system

This page concerns the necessary conditions that an optimal distributed control of the reaction-diffusion SIR model with contagious noncompliance must satisfy. The conditions are expressed through a Lagrangian and an adjoint system.

On a bounded Lipschitz domain $\Omega\subset\mathbb{R}^n$ with no-flux boundary conditions, let $S,I,R$ be the compliant and $S^*,I^*,R^*$ the noncompliant susceptible, infectious and recovered densities, $N^*=S^*+I^*+R^*$, and $I_M=(1-\alpha)I+I^*$ the actively mixing infectious density. With a diffusion rate $d_Z>0$ for each class $Z$, birth rate $b(x)\ge0$ (a fraction $\xi\in[0,1]$ born compliant), death rate $\delta>0$, transmission $\beta>0$, recovery $\gamma>0$ and maximal noncompliance transmission $\bar\mu>0$, the controlled system is

$$\partial_t S - d_S\Delta S = \xi b - \beta(1-\alpha)S I_M - (\bar\mu-\mu)S N^* + \nu S^* - \delta S,$$

$$\partial_t I - d_I\Delta I = \beta(1-\alpha)S I_M - \gamma I - (\bar\mu-\mu)I N^* + \nu I^* - \delta I,$$

$$\partial_t R - d_R\Delta R = \gamma I - (\bar\mu-\mu)R N^* + \nu R^* - \delta R,$$

$$\partial_t S^* - d_{S^*}\Delta S^* = (1-\xi)b - \beta S^* I_M + (\bar\mu-\mu)S N^* - \nu S^* - \delta S^*,$$

$$\partial_t I^* - d_{I^*}\Delta I^* = \beta S^* I_M - \gamma I^* + (\bar\mu-\mu)I N^* - \nu I^* - \delta I^*,$$

$$\partial_t R^* - d_{R^*}\Delta R^* = \gamma I^* + (\bar\mu-\mu)R N^* - \nu R^* - \delta R^*.$$

The distributed controls are $u=(\alpha,\mu,\nu)$, functions of $(x,t)$, with $\alpha\in[\underline\alpha,1]$ (reduced infectivity of compliant people under non-pharmaceutical interventions; $\underline\alpha\in(0,1]$ is its baseline value), $\mu\in[0,\bar\mu]$ (reduced spread of noncompliance) and $\nu\in[0,\bar\nu]$ (rate at which noncompliant people return to compliance; $\bar\nu>0$ is its maximal value). Controls that take values in these intervals are admissible. The birth rate $b$ is bounded, and the initial data $S_0,I_0,R_0,S^*_0,I^*_0,R^*_0$ are nonnegative and bounded. Writing $y=(S,I,R,S^*,I^*,R^*)$, the system reads $y_t-D\Delta y=F(y,u)$ with $y(\cdot,0)=y_0=(S_0,I_0,R_0,S^*_0,I^*_0,R^*_0)$. Here $D$ is the diagonal matrix of the six diffusion rates, and $F(y,u)$ collects the six right-hand sides. For $t>0$, $Q_t=\Omega\times(0,t)$.

Fix a time horizon $T>0$ and $p\in[1,\infty)$. The admissible box controls form the set $U^p_{ad}=\{u\in[L^p(Q_T)]^3:\ \underline\alpha\le\alpha\le1,\ 0\le\mu\le\bar\mu,\ 0\le\nu\le\bar\nu\ \text{a.e. in } Q_T\}$. The control-to-state map $\mathcal{M}$ sends each $u\in U^p_{ad}$ to the solution $y=(S,I,R,S^*,I^*,R^*)$ of the system on $[0,T]$.

Fix integers $m_s,m_c\ge1$. For $i=1,\dots,m_s$, let $p_i(y)=a_i^\top y+k_i$ be an affine map of the state with $a_i\in\mathbb{R}^6$ and $k_i\in\mathbb{R}$, let $p^i_s\ge1$ be an exponent, and let $\lambda_i\ge0$ be a weight. For $i=1,\dots,m_c$, let $q_i(u)=c_i^\top u+l_i$ be an affine map of the control with $c_i\in\mathbb{R}^3$ and $l_i\in\mathbb{R}$, and let $\zeta_i\ge0$ be a weight. The cost functional is

$$\mathcal{J}(y,u)=\sum_{i=1}^{m_s}\frac{\lambda_i}{p^i_s}\|p_i(y)\|^{p^i_s}_{L^{p^i_s}(Q_T)}+\sum_{i=1}^{m_c}\frac{\zeta_i}{2}\|q_i(u)\|^2_{L^2(Q_T)}.$$

For example, the state terms can be $p_1(y)=I+I^*$, total infections, and $p_2(y)=N^*$, total noncompliance.

For an admissible control $u^\circ$ with state $y^\circ=\mathcal{M}(u^\circ)$, the state equation is $y^\circ_t-D\Delta y^\circ=F(y^\circ,u^\circ)$ in $Q_T$, with $y^\circ(\cdot,0)=y_0$ and $\nabla y^\circ\cdot\mathbf{n}=0$ on $\partial\Omega$, where $\mathbf{n}$ is the outward unit normal. For a state $y$ and a control $u$, the adjoint state $\Phi=\Phi(y,u)$ is a vector of six functions on $Q_T$ that solves the backward adjoint equation

$$-\Phi_t-D\Delta\Phi=[D_yF(y,u)]^\top\Phi+\sum_{i=1}^{m_s}\lambda_i\,p_i(y)^{p^i_s-1}a_i,\qquad\nabla\Phi\cdot\mathbf{n}=0,\qquad\Phi(\cdot,T)=0.$$

Here $D_yF$ is the Jacobian matrix of $F$ with respect to $y$, and $\Phi^\circ=\Phi(y^\circ,u^\circ)$. The Lagrangian is

$$\mathcal{L}(y,u,\Phi)=\mathcal{J}(y,u)-\int_{Q_T}\Phi\cdot y_t\,dx\,dt-\int_{Q_T}\sqrt{D}\nabla\Phi\cdot\sqrt{D}\nabla y\,dx\,dt+\int_{Q_T}\Phi\cdot F(y,u)\,dx\,dt.$$

The symbol $\mathcal{L}_u$ denotes the derivative of $\mathcal{L}$ with respect to $u$, and $\langle\cdot,\cdot\rangle$ denotes the pairing between the dual of $[L^p(Q_T)]^3$ and $[L^p(Q_T)]^3$.

**Theorem.** Let $u^\circ$ be an optimal control of the problem $\min_u\mathcal{J}(\mathcal{M}(u),u)$ over the admissible box controls. If $p_i(y)\ge0$ and $q_i(u)\ge0$ for all $y$, $u$ and $i$, then $u^\circ$ satisfies a first-order optimality system: state equation, backward adjoint equation, and the variational inequality $\langle\mathcal{L}_u(y^\circ,u^\circ,\Phi^\circ),u-u^\circ\rangle\ge0$ for all admissible $u$.

## Expansion

1. Differentiability of $\mathcal{M}$ and the Lagrangian formalism give the adjoint system and the pointwise projection characterization of $u^\circ$.

## Sources

- M. Bongarti, C. Parkinson, W. Wang, *Optimal control of a reaction-diffusion epidemic model with noncompliance*, arXiv:2407.17298 (Theorems 3.10 and 3.12). <https://doi.org/10.48550/arXiv.2407.17298> Published version: European Journal of Applied Mathematics 37 (2025) 313–338, <https://doi.org/10.1017/s0956792525000130>.
