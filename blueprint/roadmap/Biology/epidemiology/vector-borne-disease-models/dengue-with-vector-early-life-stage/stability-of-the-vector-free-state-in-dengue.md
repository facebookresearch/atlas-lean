# Stability of the vector-free state in dengue

This page concerns the vector part of an age-structured dengue model, in which mosquitoes pass through an early-life stage. It asks when the state with no eggs and no mosquitoes is stable.

**Setting.** Mosquitoes pass through an early-life (egg/larva) stage $E(t)$ and are susceptible $S_v$ or infected $I_v$, with $N_v = S_v + I_v$. Eggs are laid at the Kolmogorov-type rate $f(N_v) = N_v\, g(N_v)$, where $g \ge 0$ is differentiable, $g(0) > 0$ and $g(\infty) = 0$; eggs die at rate $\mu_e$ and mature at rate $\delta$; adults die at rate $\mu_v$. The pair $(E, N_v)$ satisfies the autonomous system

$$\frac{dE}{dt} = f(N_v) - (\delta + \mu_e)E, \qquad \frac{dN_v}{dt} = \delta E - \mu_v N_v.$$

The vector-free state is the state $(E, S_v, I_v) = (0, 0, 0)$, so that $N_v = 0$. Set

$$\phi = \frac{(\delta + \mu_e)\mu_v}{\delta}.$$

**Lemma.** The vector-free state is locally asymptotically stable if $g(0) < \phi$, and unstable if $g(0) > \phi$.

## Expansion

Perturbations $e^{\psi t}$ of a vector state $(E^*, N_v^*)$ give the characteristic equation $\mathcal{H}_v(\psi) = \delta f'(N_v^*)/\big((\mu_e+\delta+\psi)(\psi+\mu_v)\big) = 1$, where $f'$ is the derivative of $f$; $\mathcal{H}_v$ is decreasing on $[0,\infty)$ only when $f'(N_v^*) > 0$. At $N_v^* = 0$ we have $f'(0) = g(0) > 0$, so $\mathcal{H}_v(0) = g(0)/\phi$. If $g(0) > \phi$, then $\mathcal{H}_v(0) > 1$ and $\mathcal{H}_v(\psi) \to 0$ as $\psi \to \infty$, so the characteristic equation has a positive root.

The source says "unstable otherwise", but its proof shows instability only for $g(0) > \phi$. At $g(0) = \phi$ instability need not hold. For example, with $\delta = \mu_e = \mu_v = 1$ and $g(N_v) = 2/(1+N_v)$, the function $V = E + 2N_v$ satisfies $V' = -2N_v^2/(1+N_v)$ on the nonnegative states, and the vector-free state is asymptotically stable. The lemma therefore makes no claim at equality.

## Sources

- F. Sanchez and J. G. Calvo, "Dengue model with early-life stage of vectors and age-structure within host", arXiv:1908.02434 (2019), Lemma 3.3 (Section 3.1), <https://doi.org/10.48550/arXiv.1908.02434>.
