# Bounded positive stabilization under H6

This page concerns an age-structured, non-autonomous logistic model of aquatic, female and male mosquitoes, controlled only through an extra removal rate on the aquatic stage. It asks whether the population can be stabilized by a bounded, positive aquatic control when the age-profile shape perturbations (the internal dynamics) do not vanish.

**Model.** Mosquitoes are split into an aquatic (immature) cohort $I(a,t)$, adult females $F(a,t)$ and adult males $M(a,t)$, with age $a\in(0,A)$. Only the aquatic stage is controlled, by an additional removal rate $P(t)\ge0$ (larvivorous predators, drainage, habitat management):

$$\partial_tI+\partial_aI+\mu\bigl(a,p(t)\bigr)I=\Gamma(t)\,I\Bigl(1-\frac{\gamma(t)}{K(t)}\int_0^AI\,da\Bigr)-P(t)\,I,$$

$$\partial_tF+\partial_aF+\mu_F(a)F=-\gamma(t)F\int_0^AF\,da,\qquad \partial_tM+\partial_aM+\mu_M(a)M=-\gamma(t)M\int_0^AM\,da,$$

with $p(t)=\int_0^AI(a,t)\,da$, egg laying $I(0,t)=\int_0^A\beta(a,m(t))F(a,t)\,da$ modulated by the effective male density $m(t)=\int_0^A\lambda(a)M(a,t)\,da$, and emergence $F(0,t)=r\int_0^Aw(a)I(a,t)\,da$, $M(0,t)=(1-r)\int_0^Aw(a)I(a,t)\,da$ with sex ratio $r\in(0,1)$. Here $\mu(a,p)$, $\mu_F(a)$, $\mu_M(a)$ are the death rates of immature individuals, females and males, $\beta(a,m)$ is the mean number of eggs a female of age $a$ lays per day, $\lambda(a)$ is the fertility of males of age $a$ and $w(a)$ is the age-dependent emergence rate; $\Gamma$, $\gamma$, $K$ are positive time-varying growth, competition and carrying-capacity coefficients with means $\Gamma^\ast,\gamma^\ast,K^\ast$; the model is well posed in $L^2(0,A)^3$.

**Equilibrium and coordinates.** For a constant control $P^\ast$ in an explicit interval $(0,\zeta_I+\Gamma^\ast)$ determined by the model data, where $\zeta_I$ is the real constant that the aquatic-stage characteristic equation of the model data determines, there is a positive equilibrium $(I^\ast,F^\ast,M^\ast)$. Solutions can be written as

$$I(a,t)=I^\ast(a)\bigl(1+\psi_I(t-a)\bigr)e^{\eta_I(t)},\quad F(a,t)=F^\ast(a)\bigl(1+\psi_F(t-a)\bigr)e^{\eta_I(t)},\quad M(a,t)=M^\ast(a)\bigl(1+\psi_M(t-a)\bigr)e^{\eta_I(t)},$$

where $\eta_I$ is a scalar "output" coordinate and the $\psi$'s (the internal dynamics) solve linear renewal (integral delay) equations driven by the normalized fecundity and emergence profiles; convergence to equilibrium is equivalent to $\eta_I\to0$ and $\psi\to0$.

**Kernels and hypothesis (H6).** $g_F$ and $g_I$ are the normalized renewal kernels of the $\psi$-equations: nonnegative functions on $(0,A)$ with $\int_0^Ag_F(a)\,da=\int_0^Ag_I(a)\,da=1$, through which $\psi_I$ is driven by past values of $\psi_F$ and $\psi_F$ by past values of $\psi_I$. Set $z_I = \bigl(\int_0^A a\,g_F(a)\,da\bigr)^{-1}$ and $z_F = \bigl(\int_0^A a\,g_I(a)\,da\bigr)^{-1}$. The symbols $\kappa_I$ and $\kappa_F$ denote positive real numbers, which weight each kernel against its scaled tail $z_I\int_a^Ag_F(s)\,ds$, respectively $z_F\int_a^Ag_I(s)\,ds$. Hypothesis (H6) says that there are $\kappa_I, \kappa_F > 0$ with

$$\int_0^A\Bigl|g_F(a) - z_I\kappa_I\int_a^Ag_F(s)\,ds\Bigr|\,da < 1, \qquad \int_0^A\Bigl|g_I(a) - z_F\kappa_F\int_a^Ag_I(s)\,ds\Bigr|\,da < 1.$$

**Lyapunov function and admissible region.** $V_I(\eta_I)=\int_0^{\eta_I}\phi_I(s)\,ds$, where $\phi_I$ is a continuous function of one real variable for which $V_I(0)=0$, $V_I(s)>0$ for $s\neq0$ and $V_I(s)\to+\infty$ as $s\to\infty$. The combined Lyapunov function $V(\eta_I,\psi_I)$ is a small-gain combination of $V_I(\eta_I)$ with a functional of the shape perturbation $\psi_I$. The admissible region is the set of pairs $(\eta_I,\psi_I)$, with $\eta_I$ real and $\psi_I$ continuous on $(-A,0)$ with values in $(-1,\infty)$, on which the stabilizing control is positive.

**Theorem.** In general (non-trivial internal dynamics), assume (H6). Then the system is globally asymptotically stabilizable by a uniformly bounded control that stays positive for all $t>0$ whenever the initial condition lies in the largest level set of the combined Lyapunov function $V(\eta_I,\psi_I)$ inside the admissible region.

## Expansion

Integrating along characteristics shows that the aquatic density at age $a$ is its birth density at time $t-a$ times a survival factor and the logistic net growth accumulated since then. This motivates the multiplicative decomposition into an equilibrium age profile, a renewal-driven shape perturbation $\psi$ and a common amplitude $e^{\eta_I}$. The shape perturbations satisfy linear renewal equations with kernels $g_F,g_I$ of total mass one, which converge to zero by the renewal theorem under aperiodicity. A small-gain combination of $V_I$ with a functional of $\psi_I$ handles the coupled case while keeping $P$ positive and bounded on suitable level sets.

## Sources

- Marius Bargo, Yacouba Simporé, "Global stabilization and emergence tracking via aquatic control in an age-structured mosquito model", arXiv (2025). Theorem 4.3. <https://doi.org/10.48550/arXiv.2511.12289>. Published version: Nonlinear Analysis: Real World Applications 92 (2026), article 104629, <https://doi.org/10.1016/j.nonrwa.2026.104629>; the locator above refers to the arXiv version.
