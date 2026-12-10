# Stability of positive vector states in dengue

This page concerns the vector part of an age-structured dengue model, in which mosquitoes pass through an early-life stage. It asks which positive vector population states exist, and when each one is stable, in terms of the vector demographic number.

**Setting.** Mosquitoes pass through an early-life (egg/larva) stage $E(t)$ and are susceptible $S_v$ or infected $I_v$, with $N_v = S_v + I_v$. Eggs are laid at the Kolmogorov-type rate $f(N_v) = N_v\, g(N_v)$, where $g \ge 0$ is differentiable, $g(0) > 0$ and $g(\infty) = 0$; eggs die at rate $\mu_e$ and mature at rate $\delta$; adults die at rate $\mu_v$. The pair $(E, N_v)$ satisfies the autonomous system

$$\frac{dE}{dt} = f(N_v) - (\delta + \mu_e)E, \qquad \frac{dN_v}{dt} = \delta E - \mu_v N_v.$$

A positive vector state is a steady state $(E^*, N_v^*)$ of this system with $E^* > 0$ and $N_v^* > 0$. The derivatives of $f$ and $g$ are $f'$ and $g'$. Set

$$\phi = \frac{(\delta + \mu_e)\mu_v}{\delta}.$$

**Lemma.** Positive vector states are the solutions of $g(N_v^*) = \phi$, each giving $(E^*, N_v^*) = (\mu_v N_v^*/\delta, N_v^*)$. Such a state is locally asymptotically stable if the vector demographic number
$$\mathcal{R}_v = \frac{f'(N_v^*)}{\phi} = 1 + g'(N_v^*)\frac{N_v^*}{\phi}$$
satisfies $\mathcal{R}_v < 1$ (i.e. $g'(N_v^*) < 0$), and unstable if $\mathcal{R}_v > 1$ (i.e. $g'(N_v^*) > 0$).

## Expansion

Linearizing the $(E, N_v)$ equations at $(E^*, N_v^*)$ gives the Jacobian with rows $(-(\delta+\mu_e),\ f'(N_v^*))$ and $(\delta,\ -\mu_v)$, whose eigenvalues are $\frac12\big(-(\delta+\mu_e+\mu_v) \pm \sqrt{(\delta+\mu_e+\mu_v)^2 - 4\mu_v(\mu_e+\delta)(1-\mathcal{R}_v)}\big)$; both have negative real part when $\mathcal{R}_v < 1$, and one is positive when $\mathcal{R}_v > 1$. Equivalently, perturbations $e^{\psi t}$ give the characteristic equation $\mathcal{H}_v(\psi) = \delta f'(N_v^*)/\big((\mu_e+\delta+\psi)(\psi+\mu_v)\big) = 1$ with $\mathcal{H}_v(0) = \mathcal{R}_v$. Several vector states can coexist when $g$ is non-monotone.

The source says "unstable otherwise". But when $\mathcal{R}_v = 1$ (that is, $g'(N_v^*) = 0$) the Jacobian has a zero eigenvalue, so linearization does not decide stability. For example, $g(N) = \phi - (N - N_0)^3$ near $N_0$ gives $\mathcal{R}_v = 1$ at a locally asymptotically stable state. The lemma therefore makes no claim in that case.

## Sources

- F. Sanchez and J. G. Calvo, "Dengue model with early-life stage of vectors and age-structure within host", arXiv:1908.02434 (2019), Lemma 3.1 and Remark 3.2 (Section 3.1), <https://doi.org/10.48550/arXiv.1908.02434>.
