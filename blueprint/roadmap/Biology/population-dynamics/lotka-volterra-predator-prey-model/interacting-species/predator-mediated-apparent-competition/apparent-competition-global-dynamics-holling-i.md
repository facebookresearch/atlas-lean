# Apparent competition global dynamics, Holling I

This page asks which equilibrium attracts every positive solution of a model in which a native prey and an invasive prey, which do not compete directly, share one predator that eats each prey at a rate proportional to its density (Holling type I response), as the predator's mortality rate changes.

**Setting.** Two prey species that do not compete directly, a native prey $u$ and an invasive prey $v$, share a predator $w$:

$$\dot u=u\Bigl(1-\frac u{K_1}\Bigr)-wf_1(u),\qquad \dot v=v\Bigl(1-\frac v{K_2}\Bigr)-wf_2(v),\qquad \dot w=w\bigl(\beta_1f_1(u)+\beta_2f_2(v)-\theta\bigr),$$

with positive initial data, carrying capacities $K_i>0$, conversion efficiencies $\beta_i>0$ and predator mortality $\theta>0$. The functional responses are Holling type I, $f_i(s)=\alpha_is$, where $\alpha_i>0$ is the rate at which the predator captures prey $i$. Let $L_i=\beta_if_i(K_i)=\alpha_i\beta_iK_i$, the predator's growth rate on prey $i$ at carrying capacity, $L=L_1+L_2$, and

$$\theta_0=\max\Bigl\{\Bigl(1-\frac{\alpha_1}{\alpha_2}\Bigr)L_1,\ \Bigl(1-\frac{\alpha_2}{\alpha_1}\Bigr)L_2\Bigr\}\in[0,L),$$

with $\theta_0=0$ iff $\alpha_1=\alpha_2$. The equilibria used below are the predator-free state $E_{uv}=(K_1,K_2,0)$, the semi-coexistence states $P_1=\bigl(\theta/(\alpha_1\beta_1),0,(L_1-\theta)/(\alpha_1L_1)\bigr)$ (prey $v$ excluded) and $P_2=\bigl(0,\theta/(\alpha_2\beta_2),(L_2-\theta)/(\alpha_2L_2)\bigr)$ (prey $u$ excluded), and the coexistence state

$$P_*=\Bigl(\frac{K_1[(\alpha_2-\alpha_1)L_2+\alpha_1\theta]}{\alpha_1L_1+\alpha_2L_2},\ \frac{K_2[(\alpha_1-\alpha_2)L_1+\alpha_2\theta]}{\alpha_1L_1+\alpha_2L_2},\ \frac{L-\theta}{\alpha_1L_1+\alpha_2L_2}\Bigr).$$

An equilibrium is globally asymptotically stable when it is stable and every solution with positive initial data converges to it.

**Theorem 2.1 (Holling type I).**
1. If $\alpha_1<\alpha_2$ (respectively $\alpha_1>\alpha_2$) and $0<\theta\le\theta_0$, then $P_1$ (respectively $P_2$) is globally asymptotically stable: the prey that is captured less efficiently excludes the other through the shared predator.
2. If $\theta_0<\theta<L$, the unique coexistence equilibrium $P_*$ is globally asymptotically stable.
3. If $\theta\ge L$, the predator-free equilibrium $E_{uv}$ is globally asymptotically stable.

## Expansion

For $\theta\ge L$ the predator cannot grow even when both prey are at carrying capacity, so $w\to0$ and the prey decouple. Below $L$, the predator persists; with linear responses, the classical Volterra-type Lyapunov function $V=\sum_i c_i(x_i-x_i^*-x_i^*\log(x_i/x_i^*))$ with suitable weights $c_i$ has a negative semidefinite derivative, and LaSalle's principle gives global convergence to whichever equilibrium is saturated (no species absent from it can invade). The threshold $\theta_0$ is where the excluded prey's invasion rate into the semi-coexistence state changes sign: low predator mortality means a high predator density at $P_1$ or $P_2$, which suppresses the prey with the larger capture rate below its viability. Thus an invasive prey that is less palatable can drive a native prey extinct purely through apparent competition, and raising predator mortality can restore coexistence.

## Sources

- Y. Lou, W. Tao, Z.-A. Wang, "Effects and biological consequences of the predator-mediated apparent competition I: ODE models", *Journal of Mathematical Biology* 91(5) (2025), 47, Theorem 2.1, <https://doi.org/10.1007/s00285-025-02286-x> (preprint arXiv:2502.00410).
