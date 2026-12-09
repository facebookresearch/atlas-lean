# Global stabilization with no internal dynamics

This page concerns an age-structured, non-autonomous logistic model of aquatic, female and male mosquitoes, controlled only through an extra removal rate on the aquatic stage. It asks which time-varying aquatic control stabilizes the population when the age-profile shape perturbations (the internal dynamics) are absent.

**Model.** Mosquitoes are split into an aquatic (immature) cohort $I(a,t)$, adult females $F(a,t)$ and adult males $M(a,t)$, with age $a\in(0,A)$. Only the aquatic stage is controlled, by an additional removal rate $P(t)\ge0$ (larvivorous predators, drainage, habitat management):

$$\partial_tI+\partial_aI+\mu\bigl(a,p(t)\bigr)I=\Gamma(t)\,I\Bigl(1-\frac{\gamma(t)}{K(t)}\int_0^AI\,da\Bigr)-P(t)\,I,$$

$$\partial_tF+\partial_aF+\mu_F(a)F=-\gamma(t)F\int_0^AF\,da,\qquad \partial_tM+\partial_aM+\mu_M(a)M=-\gamma(t)M\int_0^AM\,da,$$

with $p(t)=\int_0^AI(a,t)\,da$, egg laying $I(0,t)=\int_0^A\beta(a,m(t))F(a,t)\,da$ modulated by the effective male density $m(t)=\int_0^A\lambda(a)M(a,t)\,da$, and emergence $F(0,t)=r\int_0^Aw(a)I(a,t)\,da$, $M(0,t)=(1-r)\int_0^Aw(a)I(a,t)\,da$ with sex ratio $r\in(0,1)$. Here $\mu(a,p)$, $\mu_F(a)$, $\mu_M(a)$ are the death rates of immature individuals, females and males, $\beta(a,m)$ is the mean number of eggs a female of age $a$ lays per day, $\lambda(a)$ is the fertility of males of age $a$ and $w(a)$ is the age-dependent emergence rate; $\Gamma$, $\gamma$, $K$ are positive time-varying growth, competition and carrying-capacity coefficients with means $\Gamma^\ast,\gamma^\ast,K^\ast$; the model is well posed in $L^2(0,A)^3$.

**Equilibrium and coordinates.** For a constant control $P^\ast$ in an explicit interval $(0,\zeta_I+\Gamma^\ast)$ determined by the model data, where $\zeta_I$ is the real constant that the aquatic-stage characteristic equation of the model data determines, there is a positive equilibrium $(I^\ast,F^\ast,M^\ast)$. Solutions can be written as

$$I(a,t)=I^\ast(a)\bigl(1+\psi_I(t-a)\bigr)e^{\eta_I(t)},\quad F(a,t)=F^\ast(a)\bigl(1+\psi_F(t-a)\bigr)e^{\eta_I(t)},\quad M(a,t)=M^\ast(a)\bigl(1+\psi_M(t-a)\bigr)e^{\eta_I(t)},$$

where $\eta_I$ is a scalar "output" coordinate and the $\psi$'s (the internal dynamics) solve linear renewal (integral delay) equations driven by the normalized fecundity and emergence profiles; convergence to equilibrium is equivalent to $\eta_I\to0$ and $\psi\to0$.

**Gain and Lyapunov function.** $k_I>0$ is a constant feedback gain. $\phi_I$ is a continuous function of one real variable for which $V_I(\eta_I)=\int_0^{\eta_I}\phi_I(s)\,ds$ satisfies $V_I(0)=0$, $V_I(s)>0$ for $s\neq0$ and $V_I(s)\to+\infty$ as $s\to\infty$.

**Theorem.** If the internal dynamics vanish ($\psi_I\equiv0$), the feedback

$$P(t)=P^\ast+\bigl(\Gamma(t)-\Gamma^\ast\bigr)+k_I\Bigl(\frac{\Gamma^\ast\gamma^\ast}{K^\ast}-\frac{\Gamma(t)\gamma(t)}{K(t)}\Bigr)$$

makes the closed loop globally asymptotically stable, with a Lyapunov function $V_I(\eta_I)=\int_0^{\eta_I}\phi_I(s)\,ds$.

## Expansion

Integrating along characteristics shows that the aquatic density at age $a$ is its birth density at time $t-a$ times a survival factor and the logistic net growth accumulated since then. This motivates the multiplicative decomposition into an equilibrium age profile, a renewal-driven shape perturbation $\psi$ and a common amplitude $e^{\eta_I}$. The amplitude obeys a scalar equation in which $P(t)$ appears additively, so the control can cancel the time variation of the logistic coefficients and inject damping proportional to $k_I$; $V_I$ is then a strict Lyapunov function for $\eta_I$.

## Sources

- Marius Bargo, Yacouba Simporé, "Global stabilization and emergence tracking via aquatic control in an age-structured mosquito model", arXiv (2025). Theorem 4.1. <https://doi.org/10.48550/arXiv.2511.12289>. Published version: Nonlinear Analysis: Real World Applications 92 (2026), article 104629, <https://doi.org/10.1016/j.nonrwa.2026.104629>; the locator above refers to the arXiv version.
