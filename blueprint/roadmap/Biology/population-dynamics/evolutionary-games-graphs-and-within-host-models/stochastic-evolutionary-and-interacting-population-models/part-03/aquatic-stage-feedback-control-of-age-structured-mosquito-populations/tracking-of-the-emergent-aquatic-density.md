# Tracking of the emergent aquatic density

This page concerns an age-structured, non-autonomous logistic model of aquatic, female and male mosquitoes, controlled only through an extra removal rate on the aquatic stage. It asks how to steer the density of mosquitoes emerging from the aquatic stage along a prescribed time-varying reference trajectory with a bounded control.

**Model.** Mosquitoes are split into an aquatic (immature) cohort $I(a,t)$, adult females $F(a,t)$ and adult males $M(a,t)$, with age $a\in(0,A)$. Only the aquatic stage is controlled, by an additional removal rate $P(t)\ge0$ (larvivorous predators, drainage, habitat management):

$$\partial_tI+\partial_aI+\mu\bigl(a,p(t)\bigr)I=\Gamma(t)\,I\Bigl(1-\frac{\gamma(t)}{K(t)}\int_0^AI\,da\Bigr)-P(t)\,I,$$

$$\partial_tF+\partial_aF+\mu_F(a)F=-\gamma(t)F\int_0^AF\,da,\qquad \partial_tM+\partial_aM+\mu_M(a)M=-\gamma(t)M\int_0^AM\,da,$$

with $p(t)=\int_0^AI(a,t)\,da$, egg laying $I(0,t)=\int_0^A\beta(a,m(t))F(a,t)\,da$ modulated by the effective male density $m(t)=\int_0^A\lambda(a)M(a,t)\,da$, and emergence $F(0,t)=r\int_0^Aw(a)I(a,t)\,da$, $M(0,t)=(1-r)\int_0^Aw(a)I(a,t)\,da$ with sex ratio $r\in(0,1)$. Here $\mu(a,p)$, $\mu_F(a)$, $\mu_M(a)$ are the death rates of immature individuals, females and males, $\beta(a,m)$ is the mean number of eggs a female of age $a$ lays per day, $\lambda(a)$ is the fertility of males of age $a$ and $w(a)$ is the age-dependent emergence rate; $\Gamma$, $\gamma$, $K$ are positive time-varying growth, competition and carrying-capacity coefficients with means $\Gamma^\ast,\gamma^\ast,K^\ast$; the model is well posed in $L^2(0,A)^3$.

**Equilibrium.** For a constant control $P^\ast$ in an explicit interval $(0,\zeta_I+\Gamma^\ast)$ determined by the model data there is a positive equilibrium $(I^\ast,F^\ast,M^\ast)$. Here $\zeta_I$ is the real constant that the aquatic-stage characteristic equation of the model data determines.

**Output and gains.** Let $y(t) = \int_0^Aw(a)I(a,t)\,da$ be the emergent aquatic density, $y^\ast = \int_0^Aw(a)I^\ast(a)\,da$ its equilibrium value, $p^\ast = \int_0^AI^\ast(a)\,da/y^\ast$, $\alpha > 0$ a feedback gain, and $P_{\min}<P_{\max}$ the bounds of a prescribed interval of control values.

**Theorem.** A feedforward-plus-feedback controller $P = P_{FF} + P_{FB}$ with $P_{FB} = \alpha\ln(y/y_d)$ and

$$P_{FF}(t) = \zeta_I - \frac{\partial_ty_d(t)}{y_d(t)} + \Gamma(t) - p^\ast\frac{\Gamma(t)\gamma(t)}{K(t)}\,y_d(t),$$

with values in a prescribed interval $(P_{\min},P_{\max})$, makes $y$ track every positive differentiable reference trajectory $y_d$ that satisfies the bound

$$0 < y_d(t) < \frac{\min(2,\alpha)}{4p^\ast}\min\Bigl\{1,\frac{P_{\max} - P_{\min}}{2}\Bigr\},$$

and for which $P_{FF}$ takes values in $\bigl(\frac{4p^\ast}{\min(2,\alpha)}y_d(t)+P_{\min},\,P_{\max}-\frac{4p^\ast}{\min(2,\alpha)}y_d(t)\bigr)$ for all $t$.

## Sources

- Marius Bargo, Yacouba Simporé, "Global stabilization and emergence tracking via aquatic control in an age-structured mosquito model", arXiv (2025). Theorem 4.4. <https://doi.org/10.48550/arXiv.2511.12289>. Published version: Nonlinear Analysis: Real World Applications 92 (2026), article 104629, <https://doi.org/10.1016/j.nonrwa.2026.104629>; the locator above refers to the arXiv version.
