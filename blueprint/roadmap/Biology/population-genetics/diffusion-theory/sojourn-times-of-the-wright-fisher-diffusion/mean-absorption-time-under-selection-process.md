# Mean absorption time under selection, process form

Let $\sigma$ and $p$ be real, $\mu$ a probability measure and $(X_t)_{t \ge 0}$ a [solution of the Wright–Fisher martingale problem](../fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md) with selection coefficient $\sigma$ under $\mu$, with $X_0 = p$ almost surely. Then the [absorption time](../fixation-and-absorption-in-the-wright-fisher-dif/absorption-time.md) $\tau$ of $X$ is integrable and

$$\mathbb{E}_\mu[\tau] = T_\sigma(p),$$

where $T_\sigma$ is the [mean absorption time under selection](selection-mean-absorption-time.md) and time is in units of $2N$ generations. Since the solution takes values in $[0, 1]$ and $X_0 = p$ almost surely under a probability measure, $p \in [0, 1]$; at $p = 0$ or $p = 1$ both sides are $0$.

## Expansion

Statement prerequisites:

- [Martingale problem for the Wright–Fisher diffusion](../fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md)
- [Absorption time of a frequency path](../fixation-and-absorption-in-the-wright-fisher-dif/absorption-time.md)
- [Mean absorption time of the Wright–Fisher diffusion with selection](selection-mean-absorption-time.md)

Proof prerequisites:

- [The mean absorption time under selection solves L_σ T = −1](generator-selection-mean-absorption-time.md)
- [Mean absorption time under selection vanishes at frequency zero](selection-mean-absorption-time-left.md)
- [Mean absorption time under selection vanishes at frequency one](selection-mean-absorption-time-right.md)
- [Mean absorption time under selection is continuous up to the boundary](continuous-on-selection-mean-absorption.md)
- [Dynkin's formula at a fixed time](../fixation-and-absorption-in-the-wright-fisher-dif/integral-generator.md)
- [Optional stopping theorem in continuous time](../../../../Probability/martingales/optional-stopping-theorem/stopped-value-ae-eq-cond-exp-of-le-of-co.md)
- [Absorption in finite time](../fixation-and-absorption-in-the-wright-fisher-dif/ae-exists-absorbed.md)

## Proof sketch

This is the case $f = 1$ of Durrett's Theorem 7.12. On $(0, 1)$, $T_\sigma$ is twice continuously differentiable, as the solution formula (7.35) in the proof of Durrett's Theorem 7.16 shows, and $L_\sigma T_\sigma = -1$, so $T_\sigma(X_t) + t$ is a martingale while $X$ stays in a compact subinterval of $(0, 1)$; the derivatives of $T_\sigma$ are unbounded at $0$ and $1$, so the argument first stops $X$ on leaving $[\varepsilon, 1 - \varepsilon]$, at the exit time $\tau_\varepsilon$, and optional stopping at the bounded time $\tau_\varepsilon \wedge t$ gives $\mathbb{E}[\tau_\varepsilon \wedge t] = T_\sigma(p) - \mathbb{E}[T_\sigma(X_{\tau_\varepsilon \wedge t})]$, which is bounded since $T_\sigma$ is continuous on $[0, 1]$. Letting $t \to \infty$ and $\varepsilon \to 0$, $\tau_\varepsilon$ increases to $\tau$, since $X$ has continuous paths and is absorbed almost surely; monotone convergence makes $\tau$ integrable, and $T_\sigma(X_\tau) = 0$ with bounded convergence gives $\mathbb{E}[\tau] = T_\sigma(p)$.

## Remarks

Durrett computes the right side as the integral of the Green's function over the interval (the corollary (7.37) of Theorem 7.16); for additive selection that Green's function, (7.48) for $\sigma \ne 0$ and (7.43) for $\sigma = 0$, is the [sojourn density](../allele-age-and-the-maruyama-effect/selection-green.md) whose integral defines $T_\sigma$. Without selection $T_0$ is the [Kimura–Ohta time](selection-mean-absorption-time-zero.md), and the statement is the [Kimura–Ohta mean absorption time, process form](../fixation-and-absorption-in-the-wright-fisher-dif/integral-absorption-time.md). The [occupation-time formula](occupation-time-formula-under-selection.md) extends the statement from the constant $1$ to bounded Borel functions of the path.

## Sources

- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008), <https://doi.org/10.1007/978-0-387-78168-6>, §7.6, Theorem 7.12 (with $f = 1$); §7.7, Theorem 7.16 and the corollary (7.37); §7.8, Example 7.26, (7.48), and, for $\sigma = 0$, §7.8, Example 7.23, (7.43); Durrett's $\gamma$ is $\sigma$ here (the generator is $\frac12 x(1 - x) f'' + \gamma x(1 - x) f'$, §7.2, (7.5) and (7.6), p. 256). Read in the author's copy of the second edition, <https://www.math.duke.edu/~rtd/Gbook/PM4DNA_0317.pdf>, whose chapter and page numbers match the published edition.
