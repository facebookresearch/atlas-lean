# Basic reproduction number of the age-structured SEQIR model

**Model.** Let the [rates](../rates-2.md) $\mu_1, q_1, \gamma_1, \gamma_2, \gamma$ be nonnegative: exposed individuals develop symptoms at rate $\mu_1$ or are quarantined at rate $q_1$, quarantined individuals become infectious at rate $\gamma_1$ or recover at rate $\gamma_2$, and infectious individuals recover at rate $\gamma$. Let the age density $U$ and the factors $k_1, k_2$ of the separable contact kernel $k(a,b) = k_1(a)k_2(b)$ be continuous functions on $\mathbb R$, nonnegative at ages $a \ge 0$. Write $s, e, q, i$ for the age-specific fractions of susceptible, exposed, quarantined and infectious individuals; the recovered fraction is $r = 1 - s - e - q - i$. The force of infection is $\phi(a,t) = \int_0^\infty k_1(a)k_2(\sigma)U(\sigma)i(\sigma,t)\,d\sigma$. A [solution](../is-solution-5.md) has, for $t > 0$, $s = 1$ and $e = q = i = 0$ at age $0$, is continuous at age $0$ from the right, is differentiable in age and in time at $a, t > 0$, and satisfies there, along cohorts,

$$\begin{aligned} (\partial_t + \partial_a)s &= -\phi(a,t)s, &\quad (\partial_t + \partial_a)e &= \phi s - (\mu_1 + q_1)e,\\ (\partial_t + \partial_a)q &= q_1e - (\gamma_1 + \gamma_2)q, &\quad (\partial_t + \partial_a)i &= \mu_1e + \gamma_1q - \gamma i, \end{aligned}$$

A [steady state](../is-steady-state.md) is a profile $s, e, q, i$ of age alone with $s(0) = 1$, $e(0) = q(0) = i(0) = 0$, continuous at $0$ from the right, that satisfies the same equations without the time derivatives at every age $a > 0$, with $\phi(a) = \int_0^\infty k_1(a)k_2(\sigma)U(\sigma)i(\sigma)\,d\sigma$.

For a real level $h$ let $s_h(a) = e^{-\int_0^a hk_1}$, and let $\hat e_h$, $\hat q_h$ and $\hat\imath_h$ be the [exposed](../exposed-profile.md), [quarantined](../quarantined-profile.md) and [infectious](../infectious-profile.md) profiles of the force of infection $hk_1$, divided by $h$: $\hat e_h(a) = \int_0^a k_1(y)s_h(y)e^{(\mu_1+q_1)(y-a)}\,dy$, $\hat q_h(a) = \int_0^a q_1\hat e_h(\eta)e^{(\gamma_1+\gamma_2)(\eta-a)}\,d\eta$ and $\hat\imath_h(a) = \int_0^a(\mu_1\hat e_h + \gamma_1\hat q_h)(\sigma)e^{\gamma(\sigma-a)}\,d\sigma$. The [reproduction functional](../reproduction-functional.md) is $F(h) = \int_0^\infty k_2(b)U(b)\hat\imath_h(b)\,db$, and the basic reproduction number is $R_0 = F(0)$. The [Lyapunov functional](../lyapunov-functional.md) is $V(t) = \int_0^\infty[\alpha_1(a)e(a,t) + \alpha_2(a)q(a,t) + \alpha_3(a)i(a,t)]\,da$, with the weights $\alpha_3(a) = \int_a^\infty k_2(x)U(x)e^{\gamma(a-x)}dx$, $\alpha_2(a) = \int_a^\infty\gamma_1\alpha_3(z)e^{(\gamma_1+\gamma_2)(a-z)}dz$ and $\alpha_1(a) = \int_a^\infty(q_1\alpha_2 + \mu_1\alpha_3)(z)\,e^{(\mu_1+q_1)(a-z)}dz$. Assume that $k_2U$, $\alpha_3$ and $k_2U\hat\imath_0$ are integrable on $(0, \infty)$.

**Theorem.**

1. (Steady states.) For profiles $s, e, q, i$ and $H = \int_0^\infty k_2Ui$: they form a steady state exactly when $H = 0$ or $F(H) = 1$, and $s = s_H$, $e = H\hat e_H$, $q = H\hat q_H$, $i = H\hat\imath_H$ on $[0, \infty)$; for $H = 0$ this is the disease-free state $s = 1$, $e = q = i = 0$. The endemic steady states, those with $i \ge 0$ on $[0, \infty)$ and not identically zero there, are exactly these profiles for the levels $h > 0$ with $F(h) = 1$.
2. (Reproduction number.) $R_0 = F(0) = \mathcal R_1 + \mathcal R_2$, the sum of the contributions [through direct progression](../direct-reproduction.md) $E \to I$ and [through quarantine](../quarantine-reproduction.md) $E \to Q \to I$:

    $$\mathcal R_1 = \int_0^\infty k_2(b)U(b)e^{-\gamma b}\int_0^b\mu_1e^{(\gamma - \mu_1 - q_1)\sigma}\int_0^\sigma k_1(y)e^{(\mu_1+q_1)y}\,dy\,d\sigma\,db,$$

    $$\mathcal R_2 = \int_0^\infty k_2(x)U(x)e^{-\gamma x}\int_0^x\gamma_1e^{(\gamma - \gamma_1 - \gamma_2)y}\int_0^yq_1e^{(\gamma_1 + \gamma_2 - \mu_1 - q_1)z}\int_0^zk_1(a)e^{(\mu_1+q_1)a}\,da\,dz\,dy\,dx .$$

3. (Lyapunov bound.) Along every solution whose fractions lie in $[0, 1]$ at ages $a \ge 0$ and times $t > 0$, and whose time derivatives of $e, q, i$ are bounded at ages and times $a, t > 0$, $V$ is differentiable at every $t > 0$, with

    $$\dot V(t) = \Bigl(\int_0^\infty \alpha_1(a)s(a,t)k_1(a)\,da - 1\Bigr)\int_0^\infty k_2(b)\,i(b,t)\,U(b)\,db \le (R_0 - 1)\int_0^\infty k_2(b)\,i(b,t)\,U(b)\,db .$$

4. (Constant mortality and homogeneous mixing.) For every $\mu > 0$ and every real $\kappa$, with $U(a) = \mu e^{-\mu a}$, $k_1 \equiv 1$ and $k_2 \equiv \kappa$: $\mathcal R_1 = \kappa\mu_1/((\mu+\gamma)(\mu+\mu_1+q_1))$, $\mathcal R_2 = \kappa\gamma_1q_1/((\mu+\gamma)(\mu+\gamma_1+\gamma_2)(\mu+\mu_1+q_1))$, and

    $$R_0 = \frac{\kappa\,\mu_1}{(\mu + \gamma)(\mu + \mu_1 + q_1)} + \frac{\kappa\,\gamma_1q_1}{(\mu + \gamma)(\mu + \gamma_1 + \gamma_2)(\mu + \mu_1 + q_1)},$$

    which reduces to $\kappa\mu_1/((\mu+\gamma)(\mu+\mu_1))$ without quarantine ($q_1 = 0$).

## Sources

- Manoj Kumar, Syed Abbas, "Analysis of steady state solutions to an age structured SEQIR model with optimal vaccination", arXiv (2020). Section "Model Formulation", Section "Steady state solutions" (formula for $R_0$, Lyapunov functional, subsections "Average Age of Infection" and "Negative Exponential Survival"), Section "Optimal Vaccination" (final proposition). <https://doi.org/10.48550/arXiv.2012.10068>. Published version: Mathematical Methods in the Applied Sciences 45(17) (2022), 10718–10735, <https://doi.org/10.1002/mma.8414>; locators above refer to the arXiv version. The statement follows Eqs. (2.3), (3.1)–(3.30) and Section 3.2 of the arXiv version.
