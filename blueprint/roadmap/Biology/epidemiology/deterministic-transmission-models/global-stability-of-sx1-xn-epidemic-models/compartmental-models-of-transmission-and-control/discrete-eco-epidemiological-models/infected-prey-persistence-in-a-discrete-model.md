# Infected prey persistence in a discrete model

This page concerns a nonautonomous predator–prey model with disease in the prey, discretized by Mickens' nonstandard finite-difference method. It asks when a lower threshold built from the disease-free predator–prey dynamics keeps the infected prey from dying out in the long run.

**Model.** Discretizing a nonautonomous predator–prey model with disease in the prey by Mickens' nonstandard finite-difference method gives, for susceptible prey $S_n$, infected prey $I_n$ and predators $P_n$,

$$\begin{aligned}
S_{n+1}-S_n &= \Lambda_n - \mu_nS_{n+1} - a_n f(S_{n+1},I_n,P_n)P_n - \beta_nS_{n+1}I_n,\\
I_{n+1}-I_n &= \beta_nS_{n+1}I_n - \eta_n g(S_n,I_n,P_n)I_{n+1} - c_nI_{n+1},\\
P_{n+1}-P_n &= (r_n - b_nP_{n+1})P_n + \gamma_na_n f(S_{n+1},I_n,P_n)P_n + \theta_n\eta_n g(S_n,I_n,P_n)I_{n+1},
\end{aligned}$$

where $\Lambda_n$ is the birth rate of the prey, $\mu_n$ the death rate of susceptible prey, $\beta_n$ the incidence rate of the disease, $a_nf$ the predation of susceptible prey, $\eta_ng$ the predation of infected prey, $c_n$ the death rate of infected prey, $r_n-b_nP_{n+1}$ the vital dynamics of the predators, and $\gamma_n$ and $\theta_n$ the rates of converting susceptible and infected prey into predators. The model is taken under the source's standing hypotheses H1)–H7):
- H1) the sequences $(\Lambda_n),(a_n),(\beta_n),(\eta_n),(c_n),(r_n),(b_n),(\gamma_n),(\theta_n)$ are bounded and nonnegative, and $0<\mu_n\le c_n$;
- H2) $(\Lambda_n)$, $(r_n)$, $(b_n)$ are bounded away from $0$;
- H3) the predation functional responses $f$ (on susceptible prey) and $g$ (on infected prey) are nonnegative $C^1$ functions on $(\mathbb R^+_0)^3$; for fixed $x,z>0$, $y\mapsto f(x,y,z)$ and $y\mapsto g(x,y,z)$ are nonincreasing; for fixed $y,z>0$, $x\mapsto f(x,y,z)$ is nondecreasing and $x\mapsto g(x,y,z)$ is nonincreasing; for fixed $x,y>0$, $z\mapsto g(x,y,z)$ is nondecreasing and $z\mapsto f(x,y,z)$ is nonincreasing (the source prints $g$ in both of these last two clauses; read literally they would force $g$ to be constant in $z$, which excludes for instance the case $g=g_0(S,I)P$);
- H4) there is $\omega\in\mathbb N$ with $\limsup_{n\to\infty}\prod_{k=n}^{n+\omega}\frac{1}{1+\mu_k}<1$;
- H5) for every $p$ and every initial condition $(S_p,I_p,P_p)\in(\mathbb R^+_0)^3$ the system has a unique solution for $n\ge p$;
- H6) solutions with nonnegative (resp. positive) initial conditions stay nonnegative (resp. positive);
- H7) each solution with positive initial condition is bounded, and there is a bounded region $\mathcal R$ that contains the $\omega$-limit of all solutions with positive initial conditions.

**Auxiliary perturbed disease-free subsystems.** For a perturbation $\varepsilon\ge 0$, the source considers the two systems

$$\text{(A}_\varepsilon\text{)}\quad \begin{aligned}
x_{n+1}-x_n &= \Lambda_n-\mu_n x_{n+1}-a_n f(x_{n+1},0,z_n)z_n-\varepsilon x_n,\\
z_{n+1}-z_n &= (r_n-b_nz_{n+1})z_n+\gamma_na_n f(x_{n+1},\varepsilon,z_n)z_n,
\end{aligned}$$

$$\text{(B}_\varepsilon\text{)}\quad \begin{aligned}
x_{n+1}-x_n &= \Lambda_n-\mu_n x_{n+1}-a_n f(x_{n+1},\varepsilon,z_n)z_n,\\
z_{n+1}-z_n &= (r_n-b_nz_{n+1})z_n+\gamma_na_n f(x_{n+1},0,z_n)z_n+\theta_n\eta_n g(x_{n+1},0,z_n)\varepsilon.
\end{aligned}$$

For $\varepsilon=0$ both are the disease-free predator–prey subsystem. Hypothesis H8) says that there is a family of nonnegative solutions $(x^*_{1,\varepsilon,n},z^*_{1,\varepsilon,n})$ of (A$_\varepsilon$), one for each sufficiently small $\varepsilon>0$, such that each is globally asymptotically stable in a set containing $\{(x,z): x,z>0\}$ and $\varepsilon\mapsto(x^*_{1,\varepsilon,n},z^*_{1,\varepsilon,n})$ is continuous. Hypothesis H9) says the same for a family $(x^*_{2,\varepsilon,n},z^*_{2,\varepsilon,n})$ of solutions of (B$_\varepsilon$).

**Threshold.** Let $(x^*_n,z^*_n)$ be the globally attracting solution, with $x_0,z_0>0$, of the disease-free predator–prey subsystem (the $\varepsilon=0$ member of the family in H8)). For $\lambda \in \mathbb N$ define

$$\mathcal R^\ell(\lambda) = \liminf_{n\to\infty}\prod_{k=n}^{n+\lambda}\frac{1+\beta_kx^*_{k+1}}{1+c_k+\eta_k g(x^*_k,0,z^*_k)},$$

which, under H1)–H4), does not depend on the chosen positive solution.

**Theorem.** If $\mathcal R^\ell(\lambda) > 1$ for some $\lambda$, and the auxiliary perturbed disease-free subsystems have continuous (in the perturbation $\varepsilon$) families of globally asymptotically stable nonnegative solutions (the source's H8)–H9)), the infected prey are strongly persistent: $\liminf_n I_n > 0$.

## Expansion

From the $I$ equation, $I_{n+1} = I_n\,\frac{1+\beta_nS_{n+1}}{1+c_n+\eta_n g(S_n,I_n,P_n)}$, so infected prey grow multiplicatively by the factor appearing in the threshold. Persistence compares with the disease-free predator–prey attractor $(x^*,z^*)$ and uses continuity in the small perturbation $\varepsilon$ of the auxiliary systems to show that $I$ cannot stay near $0$.

## Sources

- Lopo F. de Jesus, César M. Silva and Helder Vilarinho, "Dynamics of a discrete eco-epidemiological model with disease in the prey", arXiv:2007.10279 (2020), Theorem 2 (Section 3), <https://doi.org/10.48550/arXiv.2007.10279>.
