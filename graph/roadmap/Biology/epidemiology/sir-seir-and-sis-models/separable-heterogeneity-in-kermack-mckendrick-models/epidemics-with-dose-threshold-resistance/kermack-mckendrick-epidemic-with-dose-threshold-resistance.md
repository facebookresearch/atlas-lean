# Kermack–McKendrick epidemic with dose-threshold resistance

**Definition.** A Kermack–McKendrick type epidemic with infectivity age and dose-threshold resistance has susceptibles $S$ with $S(0) \ge 0$, continuous on $[0, \infty)$ and satisfying $S'(t) = -S(t)I(t)$ for $t > 0$, where the force of infection $I$ is nonnegative on $[0, \infty)$ and integrable on $[0, t]$ for every $t \ge 0$, so $S(t) = S(0)e^{-J(t)}$ for $t \ge 0$ with cumulative force of infection $J(t) = \int_0^t I(s)\,ds$. Following Cooke's idea, each host has a resistance $m \ge 0$: a host infected at time $r$ becomes infective only at the time $t$ when the dose it has accumulated since infection reaches $m$, i.e. $\int_r^t I(s)\,ds = m$. Resistances are distributed across hosts by a probability measure $\nu$ on $[0,\infty)$: *fixed resistance* is $\nu = \delta_m$ with $m > 0$, and *distributed resistance* is $\nu(dm) = \sigma(m)\,dm$ with a continuous density $\sigma : \mathbb{R}_+ \to \mathbb{R}_+$. Infectives of infectivity age $a \ge 0$ have survival factor $0 \le P(a) \le 1$ and almost-everywhere nonnegative infectivity $\kappa(a)$ (neither $P(0) = 1$, monotonicity of $P$, essential boundedness of $\kappa$, nor separate measurability of $\kappa$ is required by the theorem, beyond the explicit integrability hypotheses of the Volterra equation). Onset uses the first-reaching time at a possible dose plateau. With $f(y) = 1 - e^{-y}$ and $[y]_+ = \max(y,0)$, the cumulative force of infection solves the Volterra-type equation

$$
J(t) = \int_0^t S(0) \int_{[0,\infty)} f\bigl([J(t-a) - m]_+\bigr)\,\nu(dm)\; P(a)\kappa(a)\,da + J_0(t),
$$

where $J_0$ is the nondecreasing cumulative force of infection due to the initial infectives (continuity of $J_0$ is not assumed, and $J_0(0) = 0$ follows at $t = 0$). Write $J_0^\infty = \lim_{t\to\infty} J_0(t)$, $J^\infty = \lim_{t\to\infty} J(t)$, and $S^\infty = S(0)e^{-J^\infty}$. The basic reproduction number without resistance is defined in $[0, \infty]$ as $\mathcal{R}_0^{\mathrm{ext}} = S(0)\int_0^\infty (P(a)\kappa(a))_+\,da$ using the lower Lebesgue integral of the positive part (the supremum over nonnegative measurable simple functions below it, with $0 \cdot \infty = 0$; $P\kappa$ need not be measurable), which coincides with the real integral $S(0)\int_0^\infty P(a)\kappa(a)\,da$ whenever $P\kappa$ is integrable on $[0, \infty)$.

## Expansion

Without resistance ($\nu = \delta_0$) this is the Kermack–McKendrick model with infectivity age. Resistance delays the onset of infectiousness until enough dose has accumulated, which makes the incidence a thresholded functional of the cumulative force of infection; averaging over $\nu$ smooths the threshold.

## Sources

- Joan Ponce and Horst R. Thieme, "A Kermack–McKendrick type epidemic model with double threshold phenomenon (and a possible application to Covid-19)", Journal of Mathematical Biology 92 (2026), 33, <https://doi.org/10.1007/s00285-026-02348-8>; numbering as in arXiv:2409.17278: Section 2 (the model for fixed resistance) and Section 4 (the model for distributed resistance).
