# Endemic equilibrium exists uniquely iff R0 > 1

This page asks when the SIS model with radius-dependent vaccination has an endemic equilibrium, and how many it has. The model describes random walkers with heterogeneous interaction radii in the mean-field limit. The page also gives the threshold quantity $\mathcal R_0$ and the equilibrium's formula.

**Model.** $N$ individuals perform random walks (with occasional long-range jumps) on a $D\times D$ torus at density $\rho=N/D^2$. An individual's contacts are those within its interaction radius; radii take values $r_1,\dots,r_m$ with probabilities $P(r_j)$. In the homogeneous-mixing (mean-field) limit an individual of radius $r$ meets on average $\rho\pi r^2$ others per step. Let $s(r,t)$, $i(r,t)$, $v(r,t)=1-s-i$ be the susceptible, infected and vaccinated fractions among individuals of radius $r$; infection occurs at rate $\beta$ per contact, infecteds recover to susceptible at rate $\lambda$, susceptibles of radius $r$ are vaccinated at rate $\theta(r)$, and vaccinated individuals lose protection at rate $\varphi$:

$$\frac{ds}{dt}=\lambda i-s\,\beta\rho\pi r^2\sum_{j=1}^mP(r_j)\,i(r_j,t)-\theta(r)\,s+\varphi(1-s-i),\qquad \frac{di}{dt}=-\lambda i+s\,\beta\rho\pi r^2\sum_{j=1}^mP(r_j)\,i(r_j,t).$$

The region $\{0\le s,i,\ s+i\le1\}$ is positively invariant. An endemic equilibrium is an equilibrium $(s_r^\ast,i_r^\ast)_{r=r_1,\dots,r_m}$ with $i_r^\ast>0$ for every radius $r$. The fixed-point equation for $I^\ast=\sum_jP(r_j)i^\ast_{r_j}$ is

$$I^\ast=\sum_{j=1}^mP(r_j)\frac{\beta\varphi\rho\pi r_j^2I^\ast}{\lambda(\varphi+\theta(r_j))+\beta\varphi\rho\pi r_j^2I^\ast}.$$

Define

$$\mathcal R_0=\frac{\beta\varphi\rho\pi}{\lambda}\sum_{j=1}^mP(r_j)\,\frac{r_j^2}{\varphi+\theta(r_j)}.$$

**Theorem.** An endemic equilibrium exists, and is then unique, if and only if $\mathcal R_0>1$; it is $i_r^\ast=\dfrac{\beta\varphi\rho\pi r^2I^\ast}{\lambda(\varphi+\theta(r))+\beta\varphi\rho\pi r^2I^\ast}$, where $I^\ast=\sum_jP(r_j)i^\ast_{r_j}\in(0,1)$ is the unique positive root of the corresponding fixed-point equation.

With a constant vaccination rate $\theta(r)\equiv\theta$, $\mathcal R_0=\dfrac{\beta\varphi\rho\pi}{\lambda(\varphi+\theta)}\langle r^2\rangle$, where $\langle r^2\rangle=\sum_jP(r_j)r_j^2$, is proportional to the second moment of the interaction radius, so at fixed mean radius greater heterogeneity of contact ranges increases $\mathcal R_0$.

## Expansion

At an equilibrium, solving the $i$-equation for $s$ and substituting into the $s$-equation expresses each $i^\ast_r$ through the single scalar $I^\ast=\sum_jP(r_j)i^\ast_{r_j}$, giving an equation $F(I^\ast)=0$ with $F(I)=\sum_jP(r_j)\frac{\beta\varphi\rho\pi r_j^2I}{\lambda(\varphi+\theta(r_j))+\beta\varphi\rho\pi r_j^2I}-I$ strictly concave on $[0,1]$, $F(0)=0$ and $F(1)<0$; a positive root exists, and is unique, iff $F'(0)>0$, which is exactly $\mathcal R_0>1$.

## Sources

- Xiao-Long Peng, Ze-Qiong Zhang, Junyuan Yang, Zhen Jin, "An SIS epidemic model with vaccination in a dynamical contact network of mobile individuals with heterogeneous spatial constraints", arXiv (2019). Section 3, Theorem 2, equation (9) and the remark on constant vaccination. <https://doi.org/10.48550/arXiv.1902.06393>. Published version: Communications in Nonlinear Science and Numerical Simulation 73 (2019), 52–73, <https://doi.org/10.1016/j.cnsns.2019.02.004>; the locator above refers to the arXiv version.
