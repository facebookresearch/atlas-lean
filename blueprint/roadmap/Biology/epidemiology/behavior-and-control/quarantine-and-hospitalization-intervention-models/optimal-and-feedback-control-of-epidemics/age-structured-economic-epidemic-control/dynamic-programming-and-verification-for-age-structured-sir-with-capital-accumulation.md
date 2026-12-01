# Dynamic programming and verification for age-structured SIR with capital accumulation

**Model.** Ages lie in $[0, \bar a]$. Susceptible, infected and recovered densities $s, i, r$ satisfy the McKendrick-type system

$$(\partial_t + \partial_a)s = -\lambda^{\theta,\eta} s - \mu_S(a)s, \qquad (\partial_t + \partial_a)i = \lambda^{\theta,\eta} s - \big(\mu_I(a, \Xi(t)) + \gamma(a)\big)i, \qquad (\partial_t + \partial_a)r = \gamma(a)i - \mu_R(a)r,$$

with births $s(0,t) = \int_0^{\bar a}\beta(a)\, n(a,t)\, da$ ($n = s + i + r$), $i(0,t) = r(0,t) = 0$, and the controlled force of infection

$$\lambda^{\theta,\eta}(a,t) = \frac{\theta(a,t)}{N(t)}\int_0^{\bar a} m(a,\tau)\, \theta(\tau,t)\, \eta(\tau,t)\, i(\tau,t)\, d\tau,$$

where $\theta \in [0,1]$ is a mobility (lockdown) factor, $\eta \in [0,1]$ an infectiousness factor bought by testing, $m$ the contact kernel, and the infected mortality $\mu_I$ depends on the aggregate infection load $\Xi(t) = \int_0^{\bar a} i(a,t)\,\xi(a)\,da$ (hospital congestion), with a non-negative age profile $\xi$. Capital follows

$$\dot K = F(K, L) - \int_0^{\bar a} c\, n\, da - \delta K - D\Big(\int_0^{\bar a}\eta\, i\, e\, da\Big), \qquad L = \int_0^{\bar a}(s + r)\,\alpha(a)\,\varphi(\theta)\, da,$$

and the planner maximizes, for example, the welfare $\int_0^\infty\int_0^{\bar a} e^{-\rho t}\, n^\nu u(c, \theta)\, da\, dt$ over consumption $c$, $\theta$ and $\eta$.

**Hypotheses.** $\mu_S, \mu_R > 0$ are locally integrable with $\int_0^{\bar a}\mu_S = \int_0^{\bar a}\mu_R = \infty$ (nobody survives past $\bar a$); $\mu_I(a,\kappa)$ is measurable, Lipschitz and increasing in $\kappa$ uniformly in $a$, with $\int_0^{\bar a}\mu_I(a,\kappa)\, da = \infty$ for every $\kappa$; $F(\cdot, L)$ is Lipschitz for every $L \ge 0$, with Lipschitz constants bounded uniformly in $L$; $\varphi : [0,1] \to [0,1]$ is increasing with $\varphi(1) = 1$; the age profiles $\alpha, \beta, \gamma, e$ (and the source's further profile $\xi$) are non-negative and in $L^2(0,\bar a)$; $D$ is positive and concave; $\delta > 0$ and $\nu \in [0,1]$; and $u : \mathbb{R} \times [0,1] \to \mathbb{R}$ is positive, continuous and increasing in both variables (the source's Hypothesis 3.1(i)–(viii)).

**State space and Hamiltonian (the source's Section 3 and Section 4).** With the survival probabilities $\pi_S(a) = \exp(-\int_0^a\mu_S)$ and $\pi_R(a) = \exp(-\int_0^a\mu_R)$, let

$$H = \Big\{h = (h_1,h_2,h_3) \in L^2(0,\bar a;\mathbb R^3) : \frac{h_1}{\pi_S},\ h_2,\ \frac{h_3}{\pi_R} \in L^2(0,\bar a)\Big\}, \qquad \langle h, g\rangle_H = \Big\langle\frac{h_1}{\pi_S},\frac{g_1}{\pi_S}\Big\rangle_{L^2} + \langle h_2, g_2\rangle_{L^2} + \Big\langle\frac{h_3}{\pi_R},\frac{g_3}{\pi_R}\Big\rangle_{L^2},$$

with positive cone $H_+ = \{h \in H : h_i \ge 0 \text{ a.e.}\}$; a state is $(h,K) = ((s,i,r),K)$ and a control point is $z = (c,\theta,\eta)$ with $c \ge 0$, $\theta, \eta \in [0,1]$. Write $\Lambda^{\theta,\eta}(h)(a) = \frac{\theta(a)}{\int_0^{\bar a}(h_1+h_2+h_3)}\int_0^{\bar a}m(a,\tau)\theta(\tau)\eta(\tau)h_2(\tau)\,d\tau$ for the force of infection, $\Xi(h) = \int_0^{\bar a}h_2\xi$, $L^\theta(h) = \int_0^{\bar a}(h_1+h_3)\alpha\varphi(\theta)$, $C^c(h) = \int_0^{\bar a}c(h_1+h_2+h_3)$ and $D^\eta(h) = D\big(\int_0^{\bar a}\eta h_2e\big)$. Since $H_+$ has empty interior in $H$, the problem is enlarged to the half-space $H^1_+ = \{h \in H : \langle h,\mathbf 1\rangle \ge 0\}$, whose interior is $\operatorname{Int}H^1_+ = \{h : \langle h,\mathbf 1\rangle > 0\}$ ($\mathbf 1 = (1,1,1)$); its admissible controls $\mathcal Z^1_{ad}(h_0,K_0)$ are those whose state stays in $H^1_+ \times \mathbb R_+$, and its value function is $V^1_1 \ge V_1$ (the source's (35) and (38)). The current-value Hamiltonian on $(H^1_+ \times \mathbb R) \times (D(A^*) \times \mathbb R) \times Z$ is

$$\begin{aligned}\mathbb H_{CV}(h,K,p,Q;z) ={}& \Big\langle h_1, \frac{\partial p_1}{\partial a} + \mu_Sp_1\Big\rangle_{L^2_{\pi_S}} + \Big\langle h_2, \frac{\partial p_2}{\partial a} - \gamma p_2 + \frac{\gamma}{\pi_R^2}p_3\Big\rangle_{L^2} + \Big\langle h_3, \frac{\partial p_3}{\partial a} + \mu_Rp_3\Big\rangle_{L^2_{\pi_R}} - \delta KQ \\ & - \langle\Lambda^{\theta,\eta}(h)h_1, p_1\rangle_{L^2_{\pi_S}} + \langle\Lambda^{\theta,\eta}(h)h_1, p_2\rangle_{L^2} - \langle\mu_I(\cdot,\Xi(h))h_2, p_2\rangle_{L^2} \\ & + F(K, L^\theta(h))Q - C^c(h)Q - D^\eta(h)Q + \big\langle(h_1+h_2+h_3)^\nu, u(c,\theta)\big\rangle_{L^2},\end{aligned}$$

where $\langle f,g\rangle_{L^2_\pi} = \langle f/\pi, g/\pi\rangle_{L^2}$, and $A^*$ is the adjoint of the age-transport operator $A$ with mortality and recovery (the source prints the exponent of the utility weight in its (22) as $\gamma$; the target (8) that it rewrites has $\nu$, as here). A **classical solution** of the HJB equation $\rho v = \sup_{z}\mathbb H_{CV}(h,K,D_hv,D_Kv;z)$ is a function $v : \operatorname{Int}H^1_+ \times (0,\infty) \to \mathbb R$ that is continuously Fréchet differentiable, with $D_hv(h,K) \in D(A^*)$ and $A^*D_hv$ continuous on $\operatorname{Int}H^1_+ \times (0,\infty)$, and that satisfies the equation there (the source's Definition 4.1).

**Theorem.**

1. *(Well-posedness.)* In $H$, the age-transport-with-mortality operator generates a strongly continuous semigroup on $H \times \mathbb{R}$ that leaves the positive cone invariant, the nonlinear infection and capital terms are Lipschitz, and the controlled state equation has a unique mild solution, which coincides with the solution of the PDE system.
2. *(Verification for the enlarged problem, the source's Theorem 5.2 and Corollaries 5.3–5.4.)* Let $v$ be a classical solution of the HJB equation such that $e^{-\rho T} v(h(T), K(T)) \to 0$ along every trajectory of a control in $\mathcal Z^1_{ad}(h_0,K_0)$. Then $V^1_1(h_0,K_0) \le v(h_0,K_0)$ for every $(h_0,K_0) \in \operatorname{Int}H^1_+ \times (0,\infty)$, and a control in $\mathcal Z^1_{ad}(h_0,K_0)$ that attains the supremum in the Hamiltonian along its own trajectory is optimal for the enlarged problem, with value $v(h_0,K_0)$. If the argmax admits a measurable selection $G$ and the closed-loop equation with $z = G(h, K)$ has a solution in $H^1_+ \times \mathbb R_+$, this feedback is optimal for the enlarged problem; conversely an optimal control of the enlarged problem satisfies the Hamiltonian maximum condition whenever $V^1_1$ is a classical solution with the transversality property. These statements concern the enlarged problem; as the source's Remark 5.5 notes, they solve the original problem (state constraint $H_+ \times \mathbb R_+$) only at initial data where the optimal control of the enlarged problem is shown to be admissible for the original one.

## Depends on

- [Solution of the Kermack–McKendrick SIR system](../../../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/is-solution.md)

## Expansion

Integrating along characteristics turns the infinite-mortality conditions into the boundary behavior that makes the age-transport operator dissipative in the chosen weighted norm; the weights $1/\pi_S$ and $1/\pi_R$ are put on the susceptible and recovered components but not on the infected one, because $\mu_I$ is state-dependent, which enlarges the space but keeps the nonlinearity Lipschitz. For verification, write $J$ along an admissible trajectory and apply the chain rule to $e^{-\rho t}v(h(t), K(t))$ (justified because $D_h v \in D(A^*)$): the HJB equation gives $\frac{d}{dt}\big(e^{-\rho t}v\big) \le -e^{-\rho t}\,(\text{running reward})$ with equality exactly when the control maximizes the current-value Hamiltonian; integrating to $T$ and using transversality yields both claims. The result reduces finding optimal age-targeted lockdown and testing policies to solving, even numerically, the HJB equation.

## Sources

- Giorgio Fabbri, Fausto Gozzi, Giovanni Zanco, "Verification results for age-structured models of economic–epidemics dynamics", Journal of Mathematical Economics 93 (2021), 102455, <https://doi.org/10.1016/j.jmateco.2020.102455>. Published version of arXiv:2008.07335, cited next; locators there refer to the arXiv version.
- Giorgio Fabbri, Fausto Gozzi, Giovanni Zanco, "Verification Results for Age-Structured Models of Economic-Epidemics Dynamics", arXiv (2020). Section 2 (model), Hypothesis 3.1, Proposition 3.4, Definition 4.1, Theorem 4.2, Theorem 5.2, Corollaries 5.3 and 5.4. <https://doi.org/10.48550/arXiv.2008.07335>
