# Occupation-time formula for the Wright–Fisher diffusion with selection

Let $\sigma$ and $p$ be real, $\mu$ a probability measure and $(X_t)_{t \ge 0}$ a [solution of the Wright–Fisher martingale problem](../fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md) with selection coefficient $\sigma$ under $\mu$, with $X_0 = p$ almost surely, and let $\tau$ be the [absorption time](../fixation-and-absorption-in-the-wright-fisher-dif/absorption-time.md) of $X$. Then for every bounded Borel function $g : [0, 1] \to \mathbb{R}$, the integral $\int_0^\tau g(X_t)\, dt$ is integrable and

$$\mathbb{E}_\mu\Bigl[\int_0^\tau g(X_t)\, dt\Bigr] = \int_0^1 \Psi_\sigma(p, x)\, g(x)\, dx,$$

where $\Psi_\sigma$ is the [sojourn density of the diffusion with selection](../allele-age-and-the-maruyama-effect/selection-green.md) and time is in units of $2N$ generations. So $\Psi_\sigma(p, \cdot)$ is the Lebesgue density of the expected occupation measure of $X$ before absorption. Since the solution takes values in $[0, 1]$ and $X_0 = p$ almost surely under a probability measure, $p \in [0, 1]$; at $p = 0$ or $p = 1$ both sides are $0$.

## Depends on

- [Martingale problem for the Wright–Fisher diffusion](../fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md)
- [Absorption time of a frequency path](../fixation-and-absorption-in-the-wright-fisher-dif/absorption-time.md)
- [Sojourn density of the Wright–Fisher diffusion with selection](../allele-age-and-the-maruyama-effect/selection-green.md)

## Proof depends on

- [Mean absorption time under selection, process form](mean-absorption-time-under-selection-process.md)
- [Green's representation with selection](../allele-age-and-the-maruyama-effect/generator-integral-selection-green.md)
- [Sojourn density from frequency zero vanishes](../allele-age-and-the-maruyama-effect/integral-selection-green-left.md)
- [Sojourn density from frequency one vanishes](../allele-age-and-the-maruyama-effect/integral-selection-green-right.md)
- [Continuity of the sojourn density in the starting frequency](../allele-age-and-the-maruyama-effect/continuous-selection-green-left.md)
- [Dynkin's formula at a fixed time](../fixation-and-absorption-in-the-wright-fisher-dif/integral-generator.md)
- [Optional stopping theorem in continuous time](../../../../Probability/martingales/optional-stopping-theorem/stopped-value-ae-eq-cond-exp-of-le-of-co.md)
- [Absorption in finite time](../fixation-and-absorption-in-the-wright-fisher-dif/ae-exists-absorbed.md)

## Proof sketch

For continuous $g$ this is Durrett's Theorem 7.12 with his Green's function (Theorem 7.16), which for additive selection is $\Psi_\sigma$ ((7.48) for $\sigma \ne 0$ and (7.43) for $\sigma = 0$): $v(q) = \int_0^1 \Psi_\sigma(q, x)\, g(x)\, dx$ is twice continuously differentiable on $(0, 1)$, as the solution formula (7.35) in the proof of Theorem 7.16 shows, solves $L_\sigma v = -g$ there and vanishes at $0$ and $1$, and the argument of the [mean absorption time](mean-absorption-time-under-selection-process.md), with optional stopping at $\tau_\varepsilon \wedge t$ for the exit time $\tau_\varepsilon$ from $[\varepsilon, 1 - \varepsilon]$, gives $\mathbb{E}[\int_0^\tau g(X_t)\, dt] = v(p)$, with $|\int_0^\tau g(X_t)\, dt| \le \tau \sup |g|$ integrable. Both sides are then integrals of $g$ against finite Borel measures on $[0, 1]$, the expected occupation measure of $X$ before $\tau$ and $\Psi_\sigma(p, x)\, dx$. These agree on continuous functions, and finite Borel measures on $[0, 1]$ that agree on continuous functions are equal, so the identity holds for every bounded Borel $g$.

## Remarks

The sojourn density is the [Dirichlet Green's function](../allele-age-and-the-maruyama-effect/green-function-eq-selection-green.md) of the diffusion with $a(x) = x(1 - x)$ and $b(x) = \sigma x(1 - x)$, and that Green's function is the scale Green kernel $G(p, x) = (s(p \wedge x) - s(0))(s(1) - s(p \vee x))/(s(1) - s(0))$ times the speed density $2/(a(x)\, s'(x))$, whatever the base point at which the scale function $s$ is normalized ([independence of the base point](../scale-and-speed-of-one-dimensional-diffusions/green-function-eq-scale-function-from.md)). So the statement is the case $l = 0$, $r = 1$ of the [Green function and occupation times of a one-dimensional diffusion](../selection-duality-and-general-one-dimensional-di/green-function-occupation-times-and-mean-exit-ti.md) for this diffusion. Without selection the sojourn density is the [neutral Green's function](../allele-age-and-the-maruyama-effect/selection-green-zero.md), and $g = 1$ gives the mean absorption time.

## Sources

- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008), <https://doi.org/10.1007/978-0-387-78168-6>, §7.6, Theorem 7.12; §7.7, Theorem 7.16, (7.34); §7.8, Example 7.26, (7.48), and, for $\sigma = 0$, §7.8, Example 7.23, (7.43); Durrett's $\gamma$ is $\sigma$ here (the generator is $\frac12 x(1 - x) f'' + \gamma x(1 - x) f'$, §7.2, (7.5) and (7.6), p. 256). Read in the author's copy of the second edition, <https://www.math.duke.edu/~rtd/Gbook/PM4DNA_0317.pdf>, whose chapter and page numbers match the published edition.
