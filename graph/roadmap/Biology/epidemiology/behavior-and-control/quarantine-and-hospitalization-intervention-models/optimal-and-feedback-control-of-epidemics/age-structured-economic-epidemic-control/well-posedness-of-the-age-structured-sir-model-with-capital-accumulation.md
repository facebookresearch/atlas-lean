# Well-posedness of the age-structured SIR model with capital accumulation

This page is about a social planner's model that couples an age-structured SIR epidemic, with infection-dependent mortality, to neoclassical capital accumulation, where lockdown, testing and consumption are chosen by age and time.

**Model.** Ages lie in $[0, \bar a]$. Susceptible, infected and recovered densities $s, i, r$ satisfy the McKendrick-type system

$$(\partial_t + \partial_a)s = -\lambda^{\theta,\eta} s - \mu_S(a)s, \qquad (\partial_t + \partial_a)i = \lambda^{\theta,\eta} s - \big(\mu_I(a, \Xi(t)) + \gamma(a)\big)i, \qquad (\partial_t + \partial_a)r = \gamma(a)i - \mu_R(a)r,$$

with births $s(0,t) = \int_0^{\bar a}\beta(a)\, n(a,t)\, da$ ($n = s + i + r$), $i(0,t) = r(0,t) = 0$, and the controlled force of infection

$$\lambda^{\theta,\eta}(a,t) = \frac{\theta(a,t)}{N(t)}\int_0^{\bar a} m(a,\tau)\, \theta(\tau,t)\, \eta(\tau,t)\, i(\tau,t)\, d\tau, \qquad N(t) = \int_0^{\bar a} n(a,t)\, da,$$

where $\theta \in [0,1]$ is a mobility (lockdown) factor, $\eta \in [0,1]$ an infectiousness factor bought by testing, $m$ the contact kernel, and the infected mortality $\mu_I$ depends on the aggregate infection load $\Xi(t) = \int_0^{\bar a} i(a,t)\,\xi(a)\,da$ (hospital congestion), with a non-negative age profile $\xi$. Capital follows

$$\dot K = F(K, L) - \int_0^{\bar a} c\, n\, da - \delta K - D\Big(\int_0^{\bar a}\eta\, i\, e\, da\Big), \qquad L = \int_0^{\bar a}(s + r)\,\alpha(a)\,\varphi(\theta)\, da,$$

where $c \ge 0$ is per-capita consumption.

**Hypotheses.** $\mu_S, \mu_R > 0$ are locally integrable with $\int_0^{\bar a}\mu_S = \int_0^{\bar a}\mu_R = \infty$ (nobody survives past $\bar a$); $\mu_I(a,\kappa)$ is measurable, Lipschitz and increasing in $\kappa$ uniformly in $a$, with $\int_0^{\bar a}\mu_I(a,\kappa)\, da = \infty$ for every $\kappa$; $F(\cdot, L)$ is Lipschitz for every $L \ge 0$, with Lipschitz constants bounded uniformly in $L$; $\varphi : [0,1] \to [0,1]$ is increasing with $\varphi(1) = 1$; the age profiles $\alpha, \beta, \gamma, e, \xi$ are non-negative and in $L^2(0,\bar a)$; $D$ is positive and concave; $\delta > 0$ and $\nu \in [0,1]$; and $u : \mathbb{R} \times [0,1] \to \mathbb{R}$ is positive, continuous and increasing in both variables (the source's Hypothesis 3.1(i)–(viii)).

**Hilbert-space formulation (the source's Section 3).** With the survival probabilities $\pi_S(a) = \exp(-\int_0^a\mu_S)$ and $\pi_R(a) = \exp(-\int_0^a\mu_R)$, let

$$H = \Big\{h = (h_1,h_2,h_3) \in L^2(0,\bar a;\mathbb R^3) : \frac{h_1}{\pi_S},\ h_2,\ \frac{h_3}{\pi_R} \in L^2(0,\bar a)\Big\}, \qquad \langle h, g\rangle_H = \Big\langle\frac{h_1}{\pi_S},\frac{g_1}{\pi_S}\Big\rangle_{L^2} + \langle h_2, g_2\rangle_{L^2} + \Big\langle\frac{h_3}{\pi_R},\frac{g_3}{\pi_R}\Big\rangle_{L^2},$$

with positive cone $H_+ = \{h \in H : h_i \ge 0 \text{ a.e.}\}$. Control points are $z = (c,\theta,\eta)$ in $Z = \{z \in L^2(0,\bar a;\mathbb R^3) : c \ge 0,\ \theta, \eta \in [0,1]\}$, and control strategies are $\hat z = (\hat c, \hat\theta, \hat\eta) \in L^2(\mathbb R_+; Z)$. The linear part is $\tilde A(h,K) = (Ah, -\delta K)$ on $D(A) \times \mathbb R$, where

$$Ah = \big(-\partial_a h_1 - \mu_S h_1,\ -\partial_a h_2 - \gamma h_2,\ \gamma h_2 - \partial_a h_3 - \mu_R h_3\big),$$

$$D(A) = \Big\{h \in H : \frac{h_1}{\pi_S},\ h_2,\ \frac{h_3}{\pi_R} \in W^{1,2}(0,\bar a),\ h_1(0) = \int_0^{\bar a}\beta\,(h_1 + h_2 + h_3),\ h_2(0) = h_3(0) = 0\Big\}.$$

For a control point $z$, the nonlinear part is

$$\tilde B^z(h,K) = \Big(B^{\theta,\eta}(h),\ F\big(K, L^\theta(h)\big) - C^c(h) - D^\eta(h)\Big), \qquad B^{\theta,\eta}(h) = \Big(-\Lambda^{\theta,\eta}(h)h_1,\ \Lambda^{\theta,\eta}(h)h_1 - \mu_I\big(\cdot,\Xi(h)\big)h_2,\ 0\Big),$$

defined for $h \in H_+ \setminus \{0\}$, where $\Lambda^{\theta,\eta}(h)(a) = \frac{\theta(a)}{\int_0^{\bar a}(h_1+h_2+h_3)}\int_0^{\bar a}m(a,\tau)\theta(\tau)\eta(\tau)h_2(\tau)\,d\tau$ is the force of infection, $\Xi(h) = \int_0^{\bar a}h_2\xi$, $L^\theta(h) = \int_0^{\bar a}(h_1+h_3)\alpha\varphi(\theta)$, $C^c(h) = \int_0^{\bar a}c\,(h_1+h_2+h_3)$ and $D^\eta(h) = D\big(\int_0^{\bar a}\eta h_2e\big)$. The controlled model is the Cauchy problem

$$\frac{d}{dt}(h,K)(t) = \tilde A\big(h(t),K(t)\big) + \tilde B^{\hat z(t)}\big(h(t),K(t)\big), \qquad (h,K)(0) = (h_0,K_0) \in (H_+ \setminus \{0\}) \times \mathbb R. \qquad (\ast)$$

## Depends on

- [Solution of the Kermack–McKendrick SIR system](../../../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/is-solution.md)
- [Strongly continuous semigroups of operators](../../../../../../Analysis/operator-theory/bounded-operators/invariant-subspaces-and-orbits/chaotic-semigroups-and-operators/is-czero-semigroup.md)
- [Sobolev class `W^{k,p}(U)`](../../../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)

## Proof depends on

- Standard semigroup and evolution-equation material that the source cites for this result (Iannelli and Martcheva, 2003; Iannelli, 1995; Bensoussan et al., 2007); no page on main.

## Expansion

*Source check.* The source's Proposition 3.4 states that $\tilde A$ generates a strongly continuous semigroup on $H \times \mathbb R$ that leaves $H_+ \times \mathbb R$ invariant, that $B^z$ is Lipschitz, and that its Cauchy problem (19), the counterpart of $(\ast)$ with initial data in $H_+ \times \mathbb R$, has a unique mild solution. Check these against the space $H$ and the hypotheses above before the page states them, in particular whether $B^{\theta,\eta}$ maps into $H$ and whether $A$ maps $D(A)$ into $H$.

## Sources

- Giorgio Fabbri, Fausto Gozzi, Giovanni Zanco, "Verification results for age-structured models of economic–epidemics dynamics", Journal of Mathematical Economics 93 (2021), 102455, <https://doi.org/10.1016/j.jmateco.2020.102455>. Published version of arXiv:2008.07335, cited next; locators there refer to the arXiv version.
- Giorgio Fabbri, Fausto Gozzi, Giovanni Zanco, "Verification Results for Age-Structured Models of Economic-Epidemics Dynamics", arXiv (2020). Section 2 (model), Hypothesis 3.1, Section 3 and Proposition 3.4. <https://doi.org/10.48550/arXiv.2008.07335>
