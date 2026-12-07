# Non-vaccinating ESS-AS with a premature vaccine

A population faces a non-deadly SIS epidemic and a premature vaccine. Its agents follow one of three vaccination responses: follow the crowd, free riding, or vigilant follow the crowd. This page asks when the policy that never vaccinates is evolutionarily stable against static mutations.

**Model.** A growing population with SIS-type infection is described by the infected fraction $\theta$, the vaccinated fraction $\psi$, the susceptible fraction $\phi = 1 - \theta - \psi$ and a size variable $\eta$ (the population size divided by the number of transitions so far), with infection rate $\lambda > 0$, recovery $r$, births $b$, deaths $d$ and excess deaths $d_e$, nonnegative rates with $b > d + d_e$. Agents contact the vaccination facility at rate $\nu > 0$ and vaccinate with probability $q(\theta,\psi) = \min\{\tilde q(\theta,\psi),1\}$, where the response $\tilde q$ is a *policy* $\pi(\hat\beta)$, $\hat\beta \ge 0$, of one of three families: follow the crowd $F_C$, with $\tilde q = \hat\beta\psi$; free riding $F_R$, with $\tilde q = \hat\beta\psi(1 - \psi)$; and vigilant follow the crowd $V_{FC}^1$, with $\tilde q = \hat\beta\theta\psi$. The stochastic system is approximated, via stochastic approximation, by the ODE

$$\dot\theta = \frac{\theta}{\eta\varrho}\big[\phi\lambda - r - d_e - (b - d_e\theta)\big], \qquad \dot\psi = \frac{1}{\eta\varrho}\big[q(\theta,\psi)\phi\nu - (b - d_e\theta)\psi\big], \qquad \dot\eta = \frac{b - d - d_e\theta}{\varrho} - \eta,$$

with $\varrho = b + d + d_e\theta + \lambda\theta\phi + \nu\phi + r\theta$. An *attractor* is an equilibrium of this ODE that is locally asymptotically stable in the sense of Lyapunov. Set $\rho = \lambda/(r + b + d_e)$.

**Utility and stability.** Let $(\hat\theta,\hat\psi)$ be the limit state of policy $\pi(\hat\beta)$, that is, the attractor that the ODE reaches under it. At that state, an agent vaccinating with probability $q$ pays $u(q;\pi) = q\,h(\hat\theta,\hat\psi) + p_I(\hat\theta)(c_{I_1} + c_{I_2}d_e\hat\theta)$, where $p_I(\theta) = \lambda\theta/(\lambda\theta + \nu)$ is the probability of infection before the next decision epoch, the costs are nonnegative with $c_{v_2}, \bar c_{v_2} > 0$, $c_{v_2}/0$ is read as $\infty$, and

$$h(\hat\theta,\hat\psi) = c_{v_1} + \min\Big\{\bar c_{v_2}, \frac{c_{v_2}}{\hat\psi}\Big\} - p_I(\hat\theta)\big(c_{I_1} + c_{I_2}d_e\hat\theta\big)$$

balances vaccination cost and perceived side-effect risk (lower when many are already vaccinated) against infection risk $p_I$. Here $c_{v_1}$ is the cost of vaccination, and $\min\{\bar c_{v_2}, c_{v_2}/\hat\psi\}$ is the perceived cost of side effects, capped at $\bar c_{v_2}$. Also, $c_{I_1}$ is the cost of infection without death, and $c_{I_2}d_e\hat\theta$ is the perceived chance of death after infection. A policy $\pi(\beta)$ is an **ESS-AS** if the vaccination probability $q^* = q(\theta^*,\psi^*)$ at its limit state $(\theta^*,\psi^*)$ is the unique minimiser of $u(\cdot\,;\pi(\beta))$ over $[0,1]$ and, for every static mutant strategy $q \in [0,1]$, there is $\bar\varepsilon(q) > 0$ such that $q^*$ remains the unique minimiser of the utility at the limit state of the population in which a fraction $\varepsilon \le \bar\varepsilon(q)$ of agents vaccinate with constant probability $q$. Let $h_m = h(1 - 1/\rho, 0)$, the vaccination incentive in the unvaccinated endemic state.

**Lemma.** Assume there are no excess deaths, $d_e = 0$ (the case the source analyses; then $\rho = \lambda/(r+b)$ and $h_m = c_{v_1} + \bar c_{v_2} - p_I(1 - 1/\rho)\,c_{I_1}$), and let the policies be those of one of the families $F_C$, $F_R$ and $V_{FC}^1$. If $\rho < 1$, or if $\rho > 1$ and $h_m > 0$, the non-vaccinating policy $\pi(0)$ is an ESS-AS.

## Remarks

Singh et al. state Lemma 1 "for any $\pi \in \Pi$", for their set $\Pi := \{F_C, F_R, V_{FC}^1\}$ of policies (Section 2.1). They discuss a fourth policy, $V_{FC}^2$ with $\tilde q = \beta\theta 1_{\{\theta > \Gamma\}}$ for a threshold $\Gamma$, separately, "as the system responds very differently to these agents". They leave "other behaviour patterns" for future study (Section 2.1).

They assume $\lambda > 0$ and $b > d + d_e$ (Section 2). Their value $h_m = c_{v_1} + \bar c_{v_2} - p_I(1 - 1/\rho)\,c_{I_1}$ (Eq. (12)) takes $\min\{\bar c_{v_2}, c_{v_2}/\hat\psi\}$ to be $\bar c_{v_2}$ at $\hat\psi = 0$. This presupposes $c_{v_2} > 0$ and $c_{v_2}/0 = \infty$. The signs of the other rates and costs are implicit in their model. Their ODE (11) multiplies each right-hand side by the indicator $1_{\{\eta > \delta\}}$, for a small constant $\delta > 0$. Their attractors are the equilibria of (11) "that are locally asymptotically stable in the sense of Lyapunov" (Section 4).

Their mutational stability rests on Lemma 6 (Appendix C). For $\rho > 1$ and an attractor at which $\tilde q \ne 1$, the attractor of the population in which a fraction $\varepsilon$ of agents are mutants is, for small $\varepsilon$, unique and continuous in $\varepsilon$. It equals the resident's attractor at $\varepsilon = 0$, and $h$ keeps its sign there when it is nonzero at the resident's attractor.

## Expansion

The utility is linear in $q$ with slope $h$, so the best response is $q = 0$ when $h > 0$ and $q = 1$ when $h < 0$. An ESS needs the induced equilibrium to reproduce that sign. If $\rho < 1$, the disease dies out by itself and nobody needs to vaccinate. Robustness to mutants follows from continuity of the attractor in the mutant fraction when $\tilde q \ne 1$ at the attractor (so the response is not exactly at the cap).

## Sources

- Vartika Singh, Khushboo Agarwal, Shubham, Veeraruna Kavitha, "Evolutionary Vaccination Games with Premature Vaccines to Combat Ongoing Deadly Pandemic", in Performance Evaluation Methodologies and Tools (VALUETOOLS 2021), Lecture Notes of the Institute for Computer Sciences, Social Informatics and Telecommunications Engineering 404 (2021), 185–206, <https://doi.org/10.1007/978-3-030-92511-6_12>. Read in its arXiv version, arXiv:2109.06008v1 (2021), <https://arxiv.org/abs/2109.06008v1>, whose locators are given: Section 5, Lemma 1 (proof in Appendix C); <https://doi.org/10.48550/arXiv.2109.06008>. Locators are those of arXiv:2109.06008v1; the chapter's Appendix C keeps its numbering.
