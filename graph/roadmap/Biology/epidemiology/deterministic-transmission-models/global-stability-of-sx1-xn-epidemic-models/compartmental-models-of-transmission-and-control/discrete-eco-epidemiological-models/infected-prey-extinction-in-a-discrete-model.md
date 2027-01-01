# Infected prey extinction in a discrete model

This page concerns a nonautonomous predator–prey model with disease in the prey, discretized by Mickens' nonstandard finite-difference method. It asks when an upper threshold built from the prey-only and predator-only dynamics makes the infected prey die out, and when the disease-free dynamics then attract every solution with positive initial condition.

**Model.** Discretizing a nonautonomous predator–prey model with disease in the prey by Mickens' nonstandard finite-difference method gives, for susceptible prey $S_n$, infected prey $I_n$ and predators $P_n$,

$$\begin{aligned}
S_{n+1}-S_n &= \Lambda_n - \mu_nS_{n+1} - a_n f(S_{n+1},I_n,P_n)P_n - \beta_nS_{n+1}I_n,\\
I_{n+1}-I_n &= \beta_nS_{n+1}I_n - \eta_n g(S_n,I_n,P_n)I_{n+1} - c_nI_{n+1},\\
P_{n+1}-P_n &= (r_n - b_nP_{n+1})P_n + \gamma_na_n f(S_{n+1},I_n,P_n)P_n + \theta_n\eta_n g(S_n,I_n,P_n)I_{n+1},
\end{aligned}$$

where $\Lambda_n$ is the birth rate of the prey, $\mu_n$ the death rate of susceptible prey, $\beta_n$ the incidence rate of the disease, $a_nf$ the predation of susceptible prey, $\eta_ng$ the predation of infected prey, $c_n$ the death rate of infected prey, $r_n-b_nP_{n+1}$ the vital dynamics of the predators, and $\gamma_n$ and $\theta_n$ the rates of converting susceptible and infected prey into predators. The model is taken under the source's standing hypotheses H1)–H7):
- H1) the sequences $(\Lambda_n),(a_n),(\beta_n),(\eta_n),(c_n),(r_n),(b_n),(\gamma_n),(\theta_n)$ are bounded and nonnegative, and $0<\mu_n\le c_n$;
- H2) $(\Lambda_n)$, $(r_n)$, $(b_n)$ are bounded away from $0$;
- H3) the predation functional responses $f$ (on susceptible prey) and $g$ (on infected prey) are nonnegative $C^1$ functions on $(\mathbb R^+_0)^3$; for fixed $x,z\ge0$, $y\mapsto f(x,y,z)$ and $y\mapsto g(x,y,z)$ are nonincreasing; for fixed $y,z\ge0$, $x\mapsto f(x,y,z)$ is nondecreasing and $x\mapsto g(x,y,z)$ is nonincreasing; for fixed $x,y\ge0$, $z\mapsto g(x,y,z)$ is nondecreasing and $z\mapsto f(x,y,z)$ is nonincreasing (the source prints $g$ in both of these last two clauses; read literally they would force $g$ to be constant in $z$, which excludes the case $g=g_0(S,I)P$ used below);
- H4) there is $\omega\in\mathbb N$ with $\limsup_{n\to\infty}\prod_{k=n}^{n+\omega}\frac{1}{1+\mu_k}<1$;
- H5) for every $p$ and every initial condition $(S_p,I_p,P_p)\in(\mathbb R^+_0)^3$ the system has a unique solution for $n\ge p$;
- H6) solutions with nonnegative (resp. positive) initial conditions stay nonnegative (resp. positive);
- H7) each solution with positive initial condition is bounded, and there is a bounded region $\mathcal R$ that contains the $\omega$-limit of all solutions with positive initial conditions.

**Threshold.** Let $s^*_n$ be a solution with $s_0>0$ of the prey-only equation $s_{n+1} = (\Lambda_n + s_n)/(1+\mu_n)$, and $y^*_n$ a solution with $y_0>0$ of the predator-only logistic equation $y_{n+1} = (r_n+1)y_n/(1+b_ny_n)$. For $\lambda \in \mathbb N$ define

$$\mathcal R^u(\lambda) = \limsup_{n\to\infty}\prod_{k=n}^{n+\lambda}\frac{1+\beta_ks^*_{k+1}}{1+c_k+\eta_k g(s^*_k,0,y^*_k)},$$

which, under H1)–H4), does not depend on the chosen positive solutions. The infected prey go extinct when $I_n\to 0$ as $n\to\infty$. A disease-free solution is a solution $(s^*_n,0,y^*_n)$ of the model, with $s^*_n$ and $y^*_n$ as above. It is globally attractive when $(S_n,I_n,P_n)-(s^*_n,0,y^*_n)\to 0$ as $n\to\infty$ for every solution $(S_n,I_n,P_n)$ of the model with positive initial condition. (A solution that starts with no predators keeps $P_n=0$ when $a\equiv 0$ and $g=g_0(S,I)P$, so it cannot approach $y^*_n$, which stays bounded away from $0$.)

**Theorem.** If $g(S+I,0,P) \le g(S,I,P)$ and $\mathcal R^u(\lambda) < 1$ for some $\lambda$, the infected prey go extinct. If moreover $a \equiv 0$ (no predation on susceptible prey) and $g(S,I,P) = g_0(S,I)P$, every disease-free solution is globally attractive.

## Remarks

The source's claims beyond the statement above. For periodic coefficients the thresholds reduce to products over one period, $\mathcal R^u_{\rm PER}<1$ giving extinction and $\mathcal R^\ell_{\rm PER}>1$ giving persistence together with a periodic orbit; in the autonomous case they reduce to single-step ratios $\mathcal R^u_A$ and $\mathcal R^\ell_A$ (de Jesus–Silva–Vilarinho, Sections 4.2–4.3, Corollaries 1–4).

## Sources

- Lopo F. de Jesus, César M. Silva and Helder Vilarinho, "Dynamics of a discrete eco-epidemiological model with disease in the prey", arXiv:2007.10279 (2020), Theorem 1 (Section 3), Sections 4.2–4.3 (Corollaries 1–4, periodic and autonomous cases), <https://doi.org/10.48550/arXiv.2007.10279>.
