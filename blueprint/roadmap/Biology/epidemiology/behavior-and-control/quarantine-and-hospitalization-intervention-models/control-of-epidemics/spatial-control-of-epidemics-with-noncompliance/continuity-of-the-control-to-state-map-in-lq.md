# Continuity of the control-to-state map in Lq

This page concerns how the state of the controlled reaction-diffusion SIR model with contagious noncompliance responds when the distributed controls converge weakly. The response is measured in a Lebesgue norm of the state on the space-time cylinder.

On a bounded Lipschitz domain $\Omega\subset\mathbb{R}^n$ with no-flux boundary conditions, let $S,I,R$ be the compliant and $S^*,I^*,R^*$ the noncompliant susceptible, infectious and recovered densities, $N^*=S^*+I^*+R^*$, and $I_M=(1-\alpha)I+I^*$ the actively mixing infectious density. With a diffusion rate $d_Z>0$ for each class $Z$, birth rate $b(x)\ge0$ (a fraction $\xi\in[0,1]$ born compliant), death rate $\delta>0$, transmission $\beta>0$, recovery $\gamma>0$ and maximal noncompliance transmission $\bar\mu>0$, the controlled system is

$$\partial_t S - d_S\Delta S = \xi b - \beta(1-\alpha)S I_M - (\bar\mu-\mu)S N^* + \nu S^* - \delta S,$$

$$\partial_t I - d_I\Delta I = \beta(1-\alpha)S I_M - \gamma I - (\bar\mu-\mu)I N^* + \nu I^* - \delta I,$$

$$\partial_t R - d_R\Delta R = \gamma I - (\bar\mu-\mu)R N^* + \nu R^* - \delta R,$$

$$\partial_t S^* - d_{S^*}\Delta S^* = (1-\xi)b - \beta S^* I_M + (\bar\mu-\mu)S N^* - \nu S^* - \delta S^*,$$

$$\partial_t I^* - d_{I^*}\Delta I^* = \beta S^* I_M - \gamma I^* + (\bar\mu-\mu)I N^* - \nu I^* - \delta I^*,$$

$$\partial_t R^* - d_{R^*}\Delta R^* = \gamma I^* + (\bar\mu-\mu)R N^* - \nu R^* - \delta R^*.$$

The distributed controls are $u=(\alpha,\mu,\nu)$, functions of $(x,t)$, with $\alpha\in[\underline\alpha,1]$ (reduced infectivity of compliant people under non-pharmaceutical interventions; $\underline\alpha\in(0,1]$ is its baseline value), $\mu\in[0,\bar\mu]$ (reduced spread of noncompliance) and $\nu\in[0,\bar\nu]$ (rate at which noncompliant people return to compliance; $\bar\nu>0$ is its maximal value). Controls that take values in these intervals are admissible. The birth rate $b$ is bounded, and the initial data $S_0,I_0,R_0,S^*_0,I^*_0,R^*_0$ are nonnegative and bounded. Writing $y=(S,I,R,S^*,I^*,R^*)$, the system reads $y_t-D\Delta y=F(y,u)$ with $y(\cdot,0)=y_0=(S_0,I_0,R_0,S^*_0,I^*_0,R^*_0)$. Here $D$ is the diagonal matrix of the six diffusion rates, and $F(y,u)$ collects the six right-hand sides. For $t>0$, $Q_t=\Omega\times(0,t)$.

Fix a time horizon $T>0$ and $p\in[1,\infty)$. The $L^p$ admissible controls form the set $U^p_{ad}=\{u\in[L^p(Q_T)]^3:\ \underline\alpha\le\alpha\le1,\ 0\le\mu\le\bar\mu,\ 0\le\nu\le\bar\nu\ \text{a.e. in } Q_T\}$. The control-to-state map $\mathcal{M}$ sends each $u\in U^p_{ad}$ to the solution $y=(S,I,R,S^*,I^*,R^*)$ of the system on $[0,T]$.

Let $m_s\ge1$ be an integer. For each index $i\in\{1,\dots,m_s\}$, let $p^i_s\ge1$ be a real exponent, written with superscript index $i$ and subscript $s$ (for state). These are the exponents of the state terms of the cost functional of the optimal control problem. The symbol $\max_i p^i_s$ denotes the largest of $p^1_s,\dots,p^{m_s}_s$, and for $q\ge1$ the space $L^q(Q_T)^6$ consists of six-component functions on $Q_T$ whose components are $q$-integrable. The map $\mathcal{M}$ is weak-to-strong continuous into $L^q(Q_T)^6$ when, for every sequence of admissible controls $u_k$ that converges weakly in $[L^p(Q_T)]^3$ to an admissible control $u$, the states $\mathcal{M}(u_k)$ converge to $\mathcal{M}(u)$ in the norm of $L^q(Q_T)^6$.

**Theorem.** The control-to-state map $\mathcal{M}$ on $L^p$ admissible controls is weak-to-strong continuous into $L^{\max_i p^i_s}(Q_T)^6$ for $p\ge\max\{2,\max_i p^i_s\}$.

## Sources

- M. Bongarti, C. Parkinson, W. Wang, *Optimal control of a reaction-diffusion epidemic model with noncompliance*, arXiv:2407.17298 (Corollary 3.1 of v2 and of the published version). <https://doi.org/10.48550/arXiv.2407.17298> Published version: European Journal of Applied Mathematics 37 (2025) 313–338, <https://doi.org/10.1017/s0956792525000130>.
