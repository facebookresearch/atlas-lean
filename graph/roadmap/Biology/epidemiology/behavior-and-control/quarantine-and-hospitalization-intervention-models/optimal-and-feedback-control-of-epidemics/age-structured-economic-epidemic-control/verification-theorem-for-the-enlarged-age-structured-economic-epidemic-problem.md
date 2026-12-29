# Verification theorem for the enlarged age-structured economic–epidemic problem

This page is about the planner's problem for the age-structured SIR model with capital accumulation.

**Model and state equation.** The state is $(h,K)$, where $h = (h_1,h_2,h_3) = (s,i,r)$ collects the age densities of susceptible, infected and recovered individuals on $[0,\bar a]$ and $K$ is capital, under the hypotheses of [Well-posedness of the age-structured SIR model with capital accumulation](well-posedness-of-the-age-structured-sir-model-with-capital-accumulation.md). With the survival probabilities $\pi_S(a) = \exp(-\int_0^a\mu_S)$ and $\pi_R(a) = \exp(-\int_0^a\mu_R)$, $h$ lies in

$$H = \Big\{h \in L^2(0,\bar a;\mathbb R^3) : \frac{h_1}{\pi_S},\ h_2,\ \frac{h_3}{\pi_R} \in L^2(0,\bar a)\Big\}, \qquad \langle h, g\rangle_H = \Big\langle\frac{h_1}{\pi_S},\frac{g_1}{\pi_S}\Big\rangle_{L^2} + \langle h_2, g_2\rangle_{L^2} + \Big\langle\frac{h_3}{\pi_R},\frac{g_3}{\pi_R}\Big\rangle_{L^2}.$$

A control point is $z = (c,\theta,\eta)$ with consumption $c \ge 0$, lockdown factor $\theta \in [0,1]$ and testing factor $\eta \in [0,1]$ (functions of age, forming the set $Z$), and a control strategy $\hat z = (\hat c,\hat\theta,\hat\eta)$ is in $L^2(\mathbb R_+;Z)$. The controlled state equation is $\frac{d}{dt}(h,K) = \tilde A(h,K) + \tilde B^{\hat z(t)}(h,K)$, $\tilde A(h,K) = (Ah,-\delta K)$, of that page, where $A$ is the age-transport operator with mortality and recovery,

$$Ah = \big(-\partial_a h_1 - \mu_S h_1,\ -\partial_a h_2 - \gamma h_2,\ \gamma h_2 - \partial_a h_3 - \mu_R h_3\big),$$

with domain $D(A) = \{h \in H : h_1/\pi_S,\ h_2,\ h_3/\pi_R \in W^{1,2}(0,\bar a),\ h_1(0) = \int_0^{\bar a}\beta(h_1+h_2+h_3),\ h_2(0) = h_3(0) = 0\}$, and $A^*$ is its adjoint in $H$. Write $\Lambda^{\theta,\eta}(h)(a) = \frac{\theta(a)}{\int_0^{\bar a}(h_1+h_2+h_3)}\int_0^{\bar a}m(a,\tau)\theta(\tau)\eta(\tau)h_2(\tau)\,d\tau$ for the force of infection, $\Xi(h) = \int_0^{\bar a}h_2\xi$ for the infection load, $L^\theta(h) = \int_0^{\bar a}(h_1+h_3)\alpha\varphi(\theta)$ for effective labor, $C^c(h) = \int_0^{\bar a}c(h_1+h_2+h_3)$ for consumption and $D^\eta(h) = D\big(\int_0^{\bar a}\eta h_2e\big)$ for the cost of testing.

The planner maximizes the welfare

$$J_1(h_0,K_0;\hat z) = \int_0^\infty e^{-\rho t}\int_0^{\bar a}\big(h_1 + h_2 + h_3\big)^\nu\, u(\hat c, \hat\theta)\, da\, dt,$$

evaluated along a solution $h$ of the controlled state equation with $h(0) = h_0$.

**Hamiltonian.** The current-value Hamiltonian is

$$\mathbb H_{CV}(h,K,p,Q;z) = \langle h, A^*p\rangle_H - \delta KQ + \big\langle\tilde B^z(h,K),(p,Q)\big\rangle_{H \times \mathbb R} + \big\langle(h_1+h_2+h_3)^\nu, u(c,\theta)\big\rangle_{L^2}.$$

## Depends on

- [Well-posedness of the age-structured SIR model with capital accumulation](well-posedness-of-the-age-structured-sir-model-with-capital-accumulation.md)
- [Fréchet derivative at a point](../../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Sobolev class `W^{k,p}(U)`](../../../../../../Analysis/function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)

## Proof depends on

- [Well-posedness of the age-structured SIR model with capital accumulation](well-posedness-of-the-age-structured-sir-model-with-capital-accumulation.md)
- The computation in the proof of the source's Theorem 4.2, which this proof reuses; no page on main.

## Remarks

The source's claims beyond the statement above.

- The source prints the exponent of the utility weight in its (22) as $\gamma$; its target (8) and the definition above use $\nu$.

## Expansion

*Source check.* The source poses the planner's problem, the Hamiltonian and the HJB equation on the half-space $\{h \in H : \langle h,\mathbf 1\rangle \ge 0\}$, with $\mathbf 1 = (1,1,1)$ (its (35) and Definition 4.1), and proves its verification theorem there (Theorem 5.2). Before the page states that theorem, check how the dynamics, the welfare and the Hamiltonian are defined at states outside the positive cone, and which boundary terms $\langle Ah, p\rangle_H$ produces under the birth condition, and how admissible trajectories meet the domain of a classical solution.

## Sources

- Giorgio Fabbri, Fausto Gozzi, Giovanni Zanco, "Verification results for age-structured models of economic–epidemics dynamics", Journal of Mathematical Economics 93 (2021), 102455, <https://doi.org/10.1016/j.jmateco.2020.102455>. Published version of arXiv:2008.07335, cited next; locators there refer to the arXiv version.
- Giorgio Fabbri, Fausto Gozzi, Giovanni Zanco, "Verification Results for Age-Structured Models of Economic-Epidemics Dynamics", arXiv (2020). Sections 3–4 (enlarged problem (35), (38), Hamiltonian, Definition 4.1), Definition 5.1, Theorem 5.2 and Remark 5.5. <https://doi.org/10.48550/arXiv.2008.07335>
