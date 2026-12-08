# Uniform persistence of the disease when R0 > 1

This page concerns the long-term size of the infection in the SIS model with radius-dependent vaccination, when the threshold quantity $\mathcal R_0$ exceeds one. The model describes random walkers with heterogeneous interaction radii in the mean-field limit.

**Model.** $N$ individuals perform random walks (with occasional long-range jumps) on a $D\times D$ torus at density $\rho=N/D^2$. An individual's contacts are those within its interaction radius; radii take values $r_1,\dots,r_m$ with probabilities $P(r_j)$. In the homogeneous-mixing (mean-field) limit an individual of radius $r$ meets on average $\rho\pi r^2$ others per step. Let $s(r,t)$, $i(r,t)$, $v(r,t)=1-s-i$ be the susceptible, infected and vaccinated fractions among individuals of radius $r$; infection occurs at rate $\beta$ per contact, infecteds recover to susceptible at rate $\lambda$, susceptibles of radius $r$ are vaccinated at rate $\theta(r)$, and vaccinated individuals lose protection at rate $\varphi$:

$$\frac{ds}{dt}=\lambda i-s\,\beta\rho\pi r^2\sum_{j=1}^mP(r_j)\,i(r_j,t)-\theta(r)\,s+\varphi(1-s-i),\qquad \frac{di}{dt}=-\lambda i+s\,\beta\rho\pi r^2\sum_{j=1}^mP(r_j)\,i(r_j,t).$$

The region $\{0\le s,i,\ s+i\le1\}$ is positively invariant and the disease-free equilibrium is $s_r^0=\varphi/(\varphi+\theta(r))$, $i_r^0=0$. Let $I(t)=\sum_jP(r_j)i(r_j,t)$ be the overall infected fraction. Uniform persistence means that there is one constant $\varepsilon>0$ such that every solution with $I(0)>0$ satisfies $\liminf_{t\to\infty}I(t)\ge\varepsilon$. Define

$$\mathcal R_0=\frac{\beta\varphi\rho\pi}{\lambda}\sum_{j=1}^mP(r_j)\,\frac{r_j^2}{\varphi+\theta(r_j)}.$$

**Theorem.** If $\mathcal R_0>1$ the disease is uniformly persistent.

## Expansion

The proof shows that the disease-free equilibrium repels every solution that starts with some infection, and then applies uniform persistence theory with the disease-free set as a repeller.

## Sources

- Xiao-Long Peng, Ze-Qiong Zhang, Junyuan Yang, Zhen Jin, "An SIS epidemic model with vaccination in a dynamical contact network of mobile individuals with heterogeneous spatial constraints", arXiv (2019). Section 5, Theorem 6. <https://doi.org/10.48550/arXiv.1902.06393>. Published version: Communications in Nonlinear Science and Numerical Simulation 73 (2019), 52–73, <https://doi.org/10.1016/j.cnsns.2019.02.004>; the locator above refers to the arXiv version.
