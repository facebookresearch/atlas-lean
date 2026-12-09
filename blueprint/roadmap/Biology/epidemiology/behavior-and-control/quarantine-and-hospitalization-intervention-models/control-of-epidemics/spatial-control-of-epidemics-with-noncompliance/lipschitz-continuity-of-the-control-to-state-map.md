# Lipschitz continuity of the control-to-state map

This page concerns how the state of the controlled reaction-diffusion SIR model with contagious noncompliance depends on the distributed controls. The dependence is measured in a maximal-regularity space of the parabolic system.

On a bounded domain $\Omega\subset\mathbb{R}^n$ with smooth boundary $\partial\Omega$, outward unit normal $\mathbf{n}$ and no-flux boundary conditions, let $S,I,R$ be the compliant and $S^*,I^*,R^*$ the noncompliant susceptible, infectious and recovered densities, $N^*=S^*+I^*+R^*$, and $I_M=(1-\alpha)I+I^*$ the actively mixing infectious density. With a diffusion rate $d_Z>0$ for each class $Z$, birth rate $b(x)\ge0$ (a fraction $\xi\in[0,1]$ born compliant), death rate $\delta>0$, transmission $\beta>0$, recovery $\gamma>0$ and maximal noncompliance transmission $\bar\mu>0$, the controlled system is

$$\partial_t S - d_S\Delta S = \xi b - \beta(1-\alpha)S I_M - (\bar\mu-\mu)S N^* + \nu S^* - \delta S,$$

$$\partial_t I - d_I\Delta I = \beta(1-\alpha)S I_M - \gamma I - (\bar\mu-\mu)I N^* + \nu I^* - \delta I,$$

$$\partial_t R - d_R\Delta R = \gamma I - (\bar\mu-\mu)R N^* + \nu R^* - \delta R,$$

$$\partial_t S^* - d_{S^*}\Delta S^* = (1-\xi)b - \beta S^* I_M + (\bar\mu-\mu)S N^* - \nu S^* - \delta S^*,$$

$$\partial_t I^* - d_{I^*}\Delta I^* = \beta S^* I_M - \gamma I^* + (\bar\mu-\mu)I N^* - \nu I^* - \delta I^*,$$

$$\partial_t R^* - d_{R^*}\Delta R^* = \gamma I^* + (\bar\mu-\mu)R N^* - \nu R^* - \delta R^*.$$

The distributed controls are $u=(\alpha,\mu,\nu)$, functions of $(x,t)$, with $\alpha\in[\underline\alpha,1]$ (reduced infectivity of compliant people under non-pharmaceutical interventions; $\underline\alpha\in(0,1]$ is its baseline value), $\mu\in[0,\bar\mu]$ (reduced spread of noncompliance) and $\nu\in[0,\bar\nu]$ (rate at which noncompliant people return to compliance; $\bar\nu>0$ is its maximal value). Controls that take values in these intervals are admissible. The birth rate $b$ is bounded, and the initial data $S_0,I_0,R_0,S^*_0,I^*_0,R^*_0$ are nonnegative and bounded. Writing $y=(S,I,R,S^*,I^*,R^*)$, the system reads $y_t-D\Delta y=F(y,u)$ with $y(\cdot,0)=y_0=(S_0,I_0,R_0,S^*_0,I^*_0,R^*_0)$. Here $D$ is the diagonal matrix of the six diffusion rates, and $F(y,u)$ collects the six right-hand sides. For $t>0$, $Q_t=\Omega\times(0,t)$.

Fix a time horizon $T>0$ and $p\in[1,\infty)$. The $L^p$ admissible controls form the set $U^p_{ad}=\{u\in[L^p(Q_T)]^3:\ \underline\alpha\le\alpha\le1,\ 0\le\mu\le\bar\mu,\ 0\le\nu\le\bar\nu\ \text{a.e. in } Q_T\}$. The control-to-state map sends each $u\in U^p_{ad}$ to the solution of the system on $[0,T]$.

For a Banach space $X$, the spaces $L^p(0,T;X)$, $W^{1,p}(0,T;X)$ and $C([0,T];X)$ consist of $X$-valued functions of time. Functions in the first are $p$-integrable, functions in the second are $p$-integrable with a $p$-integrable time derivative, and functions in the third are continuous. The Sobolev space $W^{k,p}(\Omega)$ consists of the functions on $\Omega$ whose derivatives up to order $k$ lie in $L^p(\Omega)$. A map is Lipschitz into $Y^6$ when there is a constant $C$ with $\|\mathcal{M}(u)-\mathcal{M}(v)\|_{Y^6}\le C\|u-v\|_{[L^p(Q_T)]^3}$ for all admissible $u,v$.

On this page the initial data are moreover regular up to time zero: for the exponent $p$ of the theorem, $y_0\in[W^{2,p}(\Omega)]^6$, and $y_0$ satisfies the no-flux compatibility condition $\nabla y_0\cdot\mathbf{n}=0$ on $\partial\Omega$.

**Theorem.** Let $\partial\Omega$ be smooth and let the initial data be nonnegative, bounded, in $[W^{2,p}(\Omega)]^6$ and compatible with the no-flux condition as above. The control-to-state map $\mathcal{M}:u\mapsto y=(S,I,R,S^*,I^*,R^*)$ on $L^p$ admissible controls is, for $p\ge2$, Lipschitz into $Y^6$, where $Y=W^{1,p}(0,T;L^p(\Omega))\cap L^p(0,T;W^{2,p}(\Omega))\cap C([0,T];W^{1,p}(\Omega))$.

## Sources

- M. Bongarti, C. Parkinson, W. Wang, *Optimal control of a reaction-diffusion epidemic model with noncompliance*, arXiv:2407.17298 (Theorem 3.2). <https://doi.org/10.48550/arXiv.2407.17298> Published version: European Journal of Applied Mathematics 37 (2025) 313–338, <https://doi.org/10.1017/s0956792525000130>.
