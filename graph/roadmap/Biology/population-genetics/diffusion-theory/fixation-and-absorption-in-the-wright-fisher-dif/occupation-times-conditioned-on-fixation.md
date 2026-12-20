# Occupation times and mean absorption time conditioned on fixation

Let $\alpha$ be real, $(\mathcal{F}_t)_{t \ge 0}$ a filtration, $\mu$ a probability measure and $(X_t)_{t \ge 0}$ a [solution of the Wright–Fisher martingale problem](is-wright-fisher-solution.md) with selection coefficient $\alpha$, without mutation, with respect to $(\mathcal{F}_t)$ and $\mu$, with $X_0 = p \in (0, 1)$ almost surely. Let $\tau$ be the [absorption time](absorption-time.md) of $X$ and $F = \{\exists t_0,\ \forall t \ge t_0,\ X_t = 1\}$ the event of fixation, whose probability is [Kimura's fixation probability](measure-real-fixation.md) $u_\alpha(p) > 0$, and write $\mathbb{E}_\mu[\,\cdot \mid F] = \mathbb{E}_\mu[\,\cdot\, \mathbf{1}_F]/u_\alpha(p)$. Then for every bounded Borel function $g : [0, 1] \to \mathbb{R}$, the integral $\int_0^\tau g(X_t)\, dt$ is integrable and

$$\mathbb{E}_\mu\Bigl[\int_0^\tau g(X_t)\, dt \Bigm| F\Bigr] = \int_0^1 \Psi_\alpha(p, x)\, \frac{u_\alpha(x)}{u_\alpha(p)}\, g(x)\, dx,$$

where $\Psi_\alpha$ is the [sojourn density of the Wright–Fisher diffusion with selection](../allele-age-and-the-maruyama-effect/selection-green.md), $u_\alpha$ is [Kimura's fixation probability](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation.md) as a function, and time is in units of $2N$ generations. So $\Psi_\alpha(p, x)\, u_\alpha(x)/u_\alpha(p)$ is the Lebesgue density of the expected occupation measure of $X$ before absorption under the law conditioned on fixation. In particular, with $g = 1$, the mean absorption time conditioned on fixation is

$$\mathbb{E}_\mu[\tau \mid F] = \int_0^1 \Psi_\alpha(p, x)\, \frac{u_\alpha(x)}{u_\alpha(p)}\, dx,$$

and in the neutral case $\alpha = 0$ it is the [neutral conditional fixation time](../selection-duality-and-general-one-dimensional-di/neutral-fixation-time.md) $\bar t_1(p) = -2(1 - p)\log(1 - p)/p$.

## Depends on

- [Martingale problem for the Wright–Fisher diffusion](is-wright-fisher-solution.md)
- [Absorption time of a frequency path](absorption-time.md)
- [Kimura's fixation probability, process form](measure-real-fixation.md)
- [Kimura's fixation probability](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation.md)
- [Sojourn density of the Wright–Fisher diffusion with selection](../allele-age-and-the-maruyama-effect/selection-green.md)
- [Neutral conditional mean time to fixation](../selection-duality-and-general-one-dimensional-di/neutral-fixation-time.md)

## Proof depends on

- [Occupation-time formula for the Wright–Fisher diffusion with selection](../sojourn-times-of-the-wright-fisher-diffusion/occupation-time-formula-under-selection.md)
- [Kimura's fixation probability is twice continuously differentiable](cont-diff-kimura-fixation.md)
- [Kimura's fixation probability solves the backward equation](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/generator-kimura-fixation.md)
- [Strict monotonicity of Kimura's fixation probability](strict-mono-kimura-fixation.md)
- [Kimura's fixation probability vanishes at frequency zero](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation-zero-right.md)
- [Kimura's fixation probability equals one at frequency one](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation-one-right.md)
- [Absorption in finite time](ae-exists-absorbed.md)
- [Hitting times of closed sets by continuous adapted processes are stopping times (continuous time)](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md)
- [Neutral fixation probability equals the initial frequency](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation-neutral.md)
- [Neutral case of the sojourn density](../allele-age-and-the-maruyama-effect/selection-green-zero.md)
- [Neutral conditional fixation time as a sojourn integral](../selection-duality-and-general-one-dimensional-di/integral-neutral-green-mul-div.md)

## Proof sketch

Write $u = u_\alpha$. As $u$ is twice continuously differentiable with $L_\alpha u = 0$, $u(X_t)$ is a bounded martingale under $\mu$; $X$ is absorbed almost surely and $u(0) = 0$, $u(1) = 1$, so $u(X_t) \to \mathbf{1}_F$ almost surely and $\mathbb{E}_\mu[\mathbf{1}_F \mid \mathcal{F}_t] = u(X_t)$. The absorption time agrees almost surely with the hitting time of $\{0, 1\}$, a stopping time, so $\{t < \tau\}$ may be replaced by an event of $\mathcal{F}_t$ and $\mathbb{E}_\mu[\mathbf{1}_F\, g(X_t) \mathbf{1}_{\{t < \tau\}}] = \mathbb{E}_\mu[(ug)(X_t) \mathbf{1}_{\{t < \tau\}}]$ for every $t$. The occupation-time formula with $g = 1$ makes $\tau$ integrable, and $|\int_0^\tau g(X_t)\, dt| \le \tau \sup |g|$, so integrating in $t$ (Fubini) gives

$$\mathbb{E}_\mu\Bigl[\mathbf{1}_F \int_0^\tau g(X_t)\, dt\Bigr] = \mathbb{E}_\mu\Bigl[\int_0^\tau (ug)(X_t)\, dt\Bigr] = \int_0^1 \Psi_\alpha(p, x)\, u(x)\, g(x)\, dx,$$

the last step by the occupation-time formula applied to the bounded Borel function $ug$. Dividing by $u(p)$ gives the statement. For $\alpha = 0$, $u_0(x) = x$ and $\Psi_0$ is the neutral Green's function, whose integral against $x/p$ is $\bar t_1(p)$.

## Remarks

The density is Durrett's conditioned Green's function $G(x, y) h(y)/h(x)$ with $h = u_\alpha$, the occupation density of the [process conditioned on fixation](conditioned-on-fixation-martingale-problem.md). For this diffusion it is the [sojourn density conditioned on fixation](../selection-duality-and-general-one-dimensional-di/conditional-green.md) $G^*$ of a general diffusion, since its Green's function is $\Psi_\alpha$ and its [scale-function ratio](../selection-duality-and-general-one-dimensional-di/fixation-prob-wright-fisher.md) is $u_\alpha$. For $x \ge p$ it equals $2 u_\alpha(x)(1 - u_\alpha(x))/(x(1 - x) u_\alpha'(x))$, which does not depend on $p$. The neutral value is also the [conditional sojourn time of the neutral diffusion](../selection-duality-and-general-one-dimensional-di/integral-conditional-green-neutral.md); it tends to $2$ as $p \to 0$.

## Sources

- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008), <https://doi.org/10.1007/978-0-387-78168-6>: §7.6, Theorem 7.12, and §7.7, Theorem 7.16, (7.34), the Green's function $G$ as the density of expected occupation times before exit; §7.8, Example 7.26, (7.48), $G$ for additive selection, $b(x) = \gamma x(1 - x)$ with $\gamma$ being $\alpha$ here; §7.9, pp. 287–291, (7.51), the Green's function $\bar G(x, y) = G(x, y) h(y)/h(x)$ of the process conditioned on $T_1 < T_0$, with $h(x) = P_x(T_1 < T_0)$; Example 7.28, (7.53), and Theorem 7.17, (7.55), the neutral case $E_x(\tau \mid T_1 < T_0) = -2(1 - x)\log(1 - x)/x$; Example 7.30, $\bar G$ for additive selection. Read in the author's copy of the second edition, <https://www.math.duke.edu/~rtd/Gbook/PM4DNA_0317.pdf>, whose chapter page ranges agree with the published edition (Chapter 7, pp. 249–312).
