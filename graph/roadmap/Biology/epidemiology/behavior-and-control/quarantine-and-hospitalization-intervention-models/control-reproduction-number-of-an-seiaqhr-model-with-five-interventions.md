# Control reproduction number of an SEIAQHR model with five interventions

**Model.** Compartments: susceptible $S$, quarantined susceptible $S_q$, exposed $E$, symptomatic infectious $I$, asymptomatic infectious $A$, quarantined infected $Q$, hospitalized $H$, recovered $R$. Constant controls $\phi_1,\dots,\phi_5\in[0,1]$ represent personal protection ($\phi_1$), contact tracing and testing of exposed individuals ($\phi_2$), treatment of timely diagnosed ($\phi_3$, acting on $A$) and delayed diagnosed ($\phi_4$, acting on $I$) infected individuals, and treatment of hospitalized individuals ($\phi_5$). Assume $\Lambda, \beta, \sigma, \mu > 0$, the other rates $\ge 0$, $\theta_1, \theta_2 \ge 0$ with $\theta_1 + \theta_2 \le 1$, and relative infectiousness factors $0 \le \eta, \rho < 1$ of asymptomatic and hospitalized individuals. With force of infection $\lambda=\beta(1-\phi_1)(I+\eta A+\rho H)$ and $\theta_3=1-\theta_1-\theta_2$,

$$\begin{aligned}\dot S&=\Lambda-\lambda S-(\omega+\mu)S+\varepsilon S_q, & \dot S_q&=\omega S-(\varepsilon+\mu)S_q,\\ \dot E&=\lambda S-(\sigma+\mu+\phi_2)E, & \dot I&=\theta_1\sigma E-(\alpha_i+\gamma_i+d+\mu+\phi_4)I,\\ \dot A&=\theta_2\sigma E-(\gamma_a+\mu+\phi_3)A, & \dot Q&=(\theta_3\sigma+\phi_2)E-(\alpha_q+\gamma_q+\mu)Q,\\ \dot H&=(\alpha_i+\phi_4)I+\phi_3A+\alpha_qQ-(\gamma_h+d+\mu+\phi_5)H, & \dot R&=(\gamma_h+\phi_5)H+\gamma_qQ+\gamma_iI+\gamma_aA-\mu R.\end{aligned}$$

**Theorem.** Write $g_1=\sigma+\mu+\phi_2$, $g_2=\alpha_i+\gamma_i+d+\mu+\phi_4$, $g_3=\gamma_a+\mu+\phi_3$, $g_4=\alpha_q+\gamma_q+\mu$, $g_5=\alpha_i+\phi_4$, $g_6=\gamma_h+d+\mu+\phi_5$, and $S^*=\Lambda(\varepsilon+\mu)/(\mu(\varepsilon+\omega+\mu))$, $S_q^*=\Lambda\omega/(\mu(\varepsilon+\omega+\mu))$. Let

$$R_c=\frac{(1-\phi_1)\beta S^*}{g_1g_2g_3g_4g_6}\Bigl(g_3g_4g_6\theta_1\sigma+g_3g_4g_5\rho\theta_1\sigma+g_2g_4g_6\eta\theta_2\sigma+g_2g_4\rho\theta_2\sigma\phi_3+g_2g_3\rho\alpha_q(\theta_3\sigma+\phi_2)\Bigr).$$

States list $(E,I,A,Q,H)$ and then $(S,S_q,R)$ and carry the sup norm. A solution is a map $x:\mathbb R\to\mathbb R^8$ that has the derivative given by the model at every $t\ge0$. The feasible region is the set of states with all eight compartments nonnegative and total population $E+I+A+Q+H+S+S_q+R\le\Lambda/\mu$. Then:

1. The disease-free state $x^*=(0,0,0,0,0,S^*,S_q^*,0)$ is an equilibrium.
2. The infected components of the field are $\mathcal F-\mathcal V$, with new infections $\mathcal F=(\lambda S,0,0,0,0)$ and the other transfers $\mathcal V$. Their Jacobians in $(E,I,A,Q,H)$ at $x^*$ are $F$, whose only nonzero row is $(1-\phi_1)\beta S^*(0,1,\eta,0,\rho)$, and the lower-triangular $V$; $F$ is entrywise nonnegative and $V$ is a nonsingular M-matrix.
3. $R_c$ is the spectral radius of $FV^{-1}$ (the [basic reproduction number of the next-generation matrix](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md) of $F$ and $V$); $FV^{-1}$ vanishes outside its first row, and its $(1,1)$ entry is $R_c$.
4. The Jacobian of the field at $x^*$ is block lower triangular, $\begin{pmatrix}F-V&0\\ C&D\end{pmatrix}$, with $C$ the Jacobian of the $(S,S_q,R)$ components of the field in $(E,I,A,Q,H)$ at $x^*$, whose rows are $(0,-\beta_eS^*,-\beta_e\eta S^*,0,-\beta_e\rho S^*)$, $0$ and $(0,\gamma_i,\gamma_a,\gamma_q,\gamma_h+\phi_5)$ with $\beta_e=(1-\phi_1)\beta$, and $D$ their Jacobian in $(S,S_q,R)$, with rows $(-(\omega+\mu),\varepsilon,0)$, $(\omega,-(\varepsilon+\mu),0)$ and $(0,0,-\mu)$. All its eigenvalues have negative real part if and only if $R_c<1$, and if $R_c>1$ it has an eigenvalue with positive real part.
5. If $R_c<1$, $x^*$ is locally exponentially stable: there are $\delta,K,\alpha>0$ such that every state $x_0$ with $\|x_0-x^*\|<\delta$ starts a solution, and every solution with $x(0)=x_0$ satisfies $\|x(t)-x^*\|\le Ke^{-\alpha t}\|x_0-x^*\|$ for all $t\ge0$.
6. If $R_c>1$, $x^*$ is unstable in the feasible region: for some $\epsilon>0$, every $\delta>0$ has a state $x_0$ of the feasible region with $\|x_0-x^*\|<\delta$ from which every solution reaches distance at least $\epsilon$ from $x^*$ at some time $t\ge0$.
7. If $R_c\le1$, $x^*$ is globally asymptotically stable in the feasible region: for every $\epsilon>0$ some $\delta>0$ keeps every solution starting in the feasible region within $\delta$ of $x^*$ within $\epsilon$ of $x^*$ for all $t\ge0$, and every solution starting in the feasible region tends to $x^*$.
8. Every state of the feasible region starts a solution, and every solution starting in the feasible region stays in it for all $t\ge0$.
9. With all $\phi_i=0$, the spectral radius of the next-generation matrix is the basic reproduction number

    $$R_0=\frac{\beta\sigma(\varepsilon+\mu)\bigl(\kappa_2\kappa_4\kappa_5\eta\theta_2+\kappa_3\kappa_4\alpha_i\rho\theta_1+\kappa_2\kappa_3\rho\theta_3\alpha_q+\kappa_3\kappa_4\kappa_5\theta_1\bigr)\Lambda}{\kappa_1\kappa_2\kappa_3\kappa_4\kappa_5\,\mu(\varepsilon+\omega+\mu)},$$

    with $\kappa_1=\sigma+\mu$, $\kappa_2=\alpha_i+\gamma_i+d+\mu$, $\kappa_3=\gamma_a+\mu$, $\kappa_4=\alpha_q+\gamma_q+\mu$ and $\kappa_5=\gamma_h+d+\mu$ (Eq. 10). It is the sum $R_0=R_{0I}+R_{0A}+R_{0H}$ of the symptomatic, asymptomatic and hospitalized contributions (Eq. 11)

    $$R_{0I}=\frac{\beta\sigma(\varepsilon+\mu)\theta_1\Lambda}{\kappa_1\kappa_2\,\mu(\varepsilon+\omega+\mu)},\qquad R_{0A}=\frac{\beta\sigma(\varepsilon+\mu)\eta\theta_2\Lambda}{\kappa_1\kappa_3\,\mu(\varepsilon+\omega+\mu)},\qquad R_{0H}=\frac{\beta\sigma(\varepsilon+\mu)\rho(\kappa_4\alpha_i\theta_1+\kappa_2\alpha_q\theta_3)\Lambda}{\kappa_1\kappa_2\kappa_4\kappa_5\,\mu(\varepsilon+\omega+\mu)}.$$

## Sources

- A. Abidemi, Z. M. Zainuddin, N. A. B. Aziz, "Impact of control interventions on COVID-19 population dynamics in Malaysia: a mathematical study", The European Physical Journal Plus (2021). <https://doi.org/10.1140/epjp/s13360-021-01205-5>, PMCID PMC7894251. Definition 1 (Eqs. 5a–5h), Theorem 1 (Eqs. 7–8), Lemma 3, Remark 1 and Theorem 3.
