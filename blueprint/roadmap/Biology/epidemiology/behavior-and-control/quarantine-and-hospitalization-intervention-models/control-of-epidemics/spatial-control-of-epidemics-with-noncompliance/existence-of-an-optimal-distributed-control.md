# Existence of an optimal distributed control

This page concerns the optimal distributed control problem for the reaction-diffusion SIR model with contagious noncompliance. It asks whether a cost that combines infections, noncompliance and control effort has a minimizer among the admissible controls.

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

**Theorem.** For cost functionals $\mathcal{J}$ of this form, the problem $\min_u\mathcal{J}(\mathcal{M}(u),u)$ over the admissible box controls admits an optimal control $u^\circ$.

## Expansion

1. Existence of an optimal control follows by the direct method with weak lower semicontinuity of $\mathcal{J}$.

## Sources

- M. Bongarti, C. Parkinson, W. Wang, *Optimal control of a reaction-diffusion epidemic model with noncompliance*, arXiv:2407.17298 (Propositions 3.4–3.5 and Corollary 3.1). <https://doi.org/10.48550/arXiv.2407.17298> Published version: European Journal of Applied Mathematics 37 (2025) 313–338, <https://doi.org/10.1017/s0956792525000130>.
