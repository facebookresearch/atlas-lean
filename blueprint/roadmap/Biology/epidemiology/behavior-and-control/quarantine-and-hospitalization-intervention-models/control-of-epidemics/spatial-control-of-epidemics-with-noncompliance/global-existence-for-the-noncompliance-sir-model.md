# Global existence for the noncompliance SIR model

This page asks whether the local classical solution of the controlled reaction-diffusion SIR model with contagious noncompliance can be continued to all times when the controls are fixed and admissible. The question is settled through bounds on the solution in $L^\infty$.

On a bounded Lipschitz domain $\Omega\subset\mathbb{R}^n$ with no-flux boundary conditions, let $S,I,R$ be the compliant and $S^*,I^*,R^*$ the noncompliant susceptible, infectious and recovered densities, $N^*=S^*+I^*+R^*$, and $I_M=(1-\alpha)I+I^*$ the actively mixing infectious density. With a diffusion rate $d_Z>0$ for each class $Z$, birth rate $b(x)\ge0$ (a fraction $\xi\in[0,1]$ born compliant), death rate $\delta>0$, transmission $\beta>0$, recovery $\gamma>0$ and maximal noncompliance transmission $\bar\mu>0$, the controlled system is

$$\partial_t S - d_S\Delta S = \xi b - \beta(1-\alpha)S I_M - (\bar\mu-\mu)S N^* + \nu S^* - \delta S,$$

$$\partial_t I - d_I\Delta I = \beta(1-\alpha)S I_M - \gamma I - (\bar\mu-\mu)I N^* + \nu I^* - \delta I,$$

$$\partial_t R - d_R\Delta R = \gamma I - (\bar\mu-\mu)R N^* + \nu R^* - \delta R,$$

$$\partial_t S^* - d_{S^*}\Delta S^* = (1-\xi)b - \beta S^* I_M + (\bar\mu-\mu)S N^* - \nu S^* - \delta S^*,$$

$$\partial_t I^* - d_{I^*}\Delta I^* = \beta S^* I_M - \gamma I^* + (\bar\mu-\mu)I N^* - \nu I^* - \delta I^*,$$

$$\partial_t R^* - d_{R^*}\Delta R^* = \gamma I^* + (\bar\mu-\mu)R N^* - \nu R^* - \delta R^*.$$

The distributed controls are $u=(\alpha,\mu,\nu)$, functions of $(x,t)$, with $\alpha\in[\underline\alpha,1]$ (reduced infectivity of compliant people under non-pharmaceutical interventions; $\underline\alpha\in(0,1]$ is its baseline value), $\mu\in[0,\bar\mu]$ (reduced spread of noncompliance) and $\nu\in[0,\bar\nu]$ (rate at which noncompliant people return to compliance; $\bar\nu>0$ is its maximal value). Controls that take values in these intervals are admissible. The birth rate $b$ is bounded, and the initial data $S_0,I_0,R_0,S^*_0,I^*_0,R^*_0$ are nonnegative and bounded. Writing $y=(S,I,R,S^*,I^*,R^*)$, the system reads $y_t-D\Delta y=F(y,u)$ with $y(\cdot,0)=y_0=(S_0,I_0,R_0,S^*_0,I^*_0,R^*_0)$. Here $D$ is the diagonal matrix of the six diffusion rates, and $F(y,u)$ collects the six right-hand sides. For $t>0$, $Q_t=\Omega\times(0,t)$.

A classical solution on $[0,T)$ is a function $y$ with the following properties. It is continuous from $[0,T)$ into $[L^1(\Omega)]^6$ and bounded on $\Omega\times[0,T-\tau]$ for every $\tau\in(0,T)$. Its time derivative and its first and second spatial derivatives lie in $L^p(\Omega\times(\tau,T-\tau))$ for every $\tau\in(0,T/2)$. It satisfies the system almost everywhere.

**Theorem.** For nonnegative bounded data and admissible controls, the unique local classical solution stays bounded in every $L^p(Q_t)$, $p<\infty$, and then in $L^\infty(Q_t)$ on every finite time interval; hence it exists globally in time.

## Proof depends on

- [Lp bounds for the noncompliance SIR model](lp-bounds-for-the-noncompliance-sir-model.md)

## Expansion

1. The mass identity for the total population and Pierre's $L^p$-duality estimates for systems with mass control give $L^p$ bounds. The quadratic reaction terms then allow a bootstrap to $L^\infty$.

## Sources

- M. Bongarti, C. Parkinson, W. Wang, *Optimal control of a reaction-diffusion epidemic model with noncompliance*, arXiv:2407.17298 (Theorem 2.2). <https://doi.org/10.48550/arXiv.2407.17298> Published version: European Journal of Applied Mathematics 37 (2025) 313–338, <https://doi.org/10.1017/s0956792525000130>.
