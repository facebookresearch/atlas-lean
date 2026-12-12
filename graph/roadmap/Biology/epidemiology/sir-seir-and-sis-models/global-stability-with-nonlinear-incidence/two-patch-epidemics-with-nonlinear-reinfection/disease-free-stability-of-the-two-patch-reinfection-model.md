# Disease-free stability of the two-patch reinfection model

For patches $j\in\{u,r\}$ (urban, rural) let $S_j$, $I_j$, $\widetilde S_j$ be susceptible, infected and post-recovery susceptible numbers, $N_j=S_j+I_j+\widetilde S_j$, with equal birth and death rate $\mu_j>0$, infection rate $\beta_j\ge0$, recovery rate $\gamma_j>0$, reinfection rate $\rho_j\ge0$, and constant movement fractions $\delta_{ur}>0$ (urban to rural) and $\delta_{ru}>0$ (rural to urban). The urban equations are

$$\begin{aligned}\dot S_u&=\mu_uN_u-\beta_u\frac{I_u}{N_u}S_u-\mu_uS_u+\delta_{ru}S_r-\delta_{ur}S_u,\\ \dot I_u&=\beta_u\frac{I_u}{N_u}S_u-(\mu_u+\gamma_u)I_u+\rho_u\frac{I_u}{N_u}\widetilde S_u+\delta_{ru}I_r-\delta_{ur}I_u,\\ \dot{\widetilde S}_u&=\gamma_uI_u-\rho_u\frac{I_u}{N_u}\widetilde S_u-\mu_u\widetilde S_u+\delta_{ru}\widetilde S_r-\delta_{ur}\widetilde S_u,\end{aligned}$$

and the rural equations are obtained by swapping $u\leftrightarrow r$. Total patch sizes obey the linear system $\dot N_u=-\delta_{ur}N_u+\delta_{ru}N_r=-\dot N_r$. The local basic reproduction numbers are

$$\mathcal R_{0u}=\frac{\beta_u}{\gamma_u+\mu_u},\qquad \mathcal R_{0r}=\frac{\beta_r}{\gamma_r+\mu_r}.$$

**Theorem.** Suppose

$$\mathcal R_{0u}<1+\frac{\delta_{ur}}{\mu_u+\gamma_u},\qquad \mathcal R_{0r}<1+\frac{\delta_{ru}}{\mu_r+\gamma_r},$$

$$\frac{\delta_{ur}}{\mu_u+\gamma_u}\cdot\frac{\delta_{ru}}{\mu_r+\gamma_r}<\Big(\mathcal R_{0u}-1-\frac{\delta_{ur}}{\mu_u+\gamma_u}\Big)\Big(\mathcal R_{0r}-1-\frac{\delta_{ru}}{\mu_r+\gamma_r}\Big).$$

Then, for $S_u^*,S_r^*>0$ with $\delta_{ur}S_u^*=\delta_{ru}S_r^*$, the disease-free steady state $(S_u^*,0,0,S_r^*,0,0)$ is locally asymptotically stable among nonnegative states with the same total population $S_u^*+S_r^*$: for solutions defined for all $t\ge0$ that start from such states, it is Lyapunov stable, and it attracts every such solution that starts close enough to it. These conditions hold whenever $\mathcal R_{0u}<1$ and $\mathcal R_{0r}<1$.

## Remarks

The source's claims beyond the statement above. Calvo, Hernández, Porter and Sanchez, arXiv:1907.08887v1, Abstract: "From our analysis and computational experiments, we illustrate that population movement plays an important role in disease dynamics. In some cases, it can be rather beneficial, as it can enlarge the region of stability of a disease-free steady state."

## Sources

- J. G. Calvo, A. Hernández, M. A. Porter and F. Sanchez, *A two-patch epidemic model with nonlinear reinfection*, Revista de Matemática: Teoría y Aplicaciones 27 (2020), no. 1, 23–48, <https://doi.org/10.15517/rmta.v27i1.39946>; preprint arXiv:1907.08887 (2019), Section 2 and Lemma 3.1 (Section 3.1). <https://doi.org/10.48550/arXiv.1907.08887>
