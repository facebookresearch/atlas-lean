# Doob h-transform: the Wright–Fisher diffusion conditioned on fixation

Let $\alpha$ be real, $(\mathcal{F}_t)_{t \ge 0}$ a filtration, $\mu$ a probability measure and $(X_t)_{t \ge 0}$ a [solution of the Wright–Fisher martingale problem](is-wright-fisher-solution.md) with selection coefficient $\alpha$, without mutation, with respect to $(\mathcal{F}_t)$ and $\mu$, with $X_0 = p \in (0, 1)$ almost surely. Let $F = \{\exists t_0,\ \forall t \ge t_0,\ X_t = 1\}$ be the event of fixation, whose probability is [Kimura's fixation probability](measure-real-fixation.md) $u_\alpha(p) > 0$, and let $\mathbb{Q} = \mu(\,\cdot \mid F) = \mu(\,\cdot \cap F)/u_\alpha(p)$. Let

$$b^{\mathrm{fix}}_\alpha(x) = \alpha x(1 - x) + x(1 - x)\,\frac{u_\alpha'(x)}{u_\alpha(x)} \quad (0 < x \le 1), \qquad b^{\mathrm{fix}}_\alpha(0) = 1,$$

where $u_\alpha$ is [Kimura's fixation probability](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation.md) as a function; $b^{\mathrm{fix}}_\alpha$ is continuous on $[0, 1]$, since $u_\alpha(0) = 0 < u_\alpha'(0)$. Then for every twice continuously differentiable $f : \mathbb{R} \to \mathbb{R}$, the process

$$f(X_t) - f(X_0) - \int_0^t L^{\mathrm{fix}}_\alpha f(X_s)\, ds, \qquad L^{\mathrm{fix}}_\alpha f(x) = \tfrac12 x(1 - x) f''(x) + b^{\mathrm{fix}}_\alpha(x) f'(x),$$

is an $(\mathcal{F}_t)$-martingale under $\mathbb{Q}$: under the law conditioned on fixation, $X$ solves the martingale problem for $L^{\mathrm{fix}}_\alpha$ with these test functions. In the neutral case $\alpha = 0$, $u_0(x) = x$ and $b^{\mathrm{fix}}_0(x) = 1 - x$. Time is in units of $2N$ generations.

## Depends on

- [Martingale problem for the Wright–Fisher diffusion](is-wright-fisher-solution.md)
- [Kimura's fixation probability, process form](measure-real-fixation.md)
- [Kimura's fixation probability](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation.md)

## Proof depends on

- [Kimura's fixation probability is twice continuously differentiable](cont-diff-kimura-fixation.md)
- [Kimura's fixation probability solves the backward equation](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/generator-kimura-fixation.md)
- [Derivative of Kimura's fixation probability at a point](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/has-deriv-at-kimura-fixation.md)
- [Positivity of Kimura's slope constant](kimura-slope-pos.md)
- [Strict monotonicity of Kimura's fixation probability](strict-mono-kimura-fixation.md)
- [Kimura's fixation probability vanishes at frequency zero](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation-zero-right.md)
- [Kimura's fixation probability equals one at frequency one](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation-one-right.md)
- [Neutral fixation probability equals the initial frequency](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation-neutral.md)
- [Absorption in finite time](ae-exists-absorbed.md)

## Proof sketch

Write $u = u_\alpha$. Since $u'(x) = K_\alpha e^{-2\alpha x}$ with $K_\alpha > 0$, $u(0) = 0$ and $u > 0$ on $(0, 1]$, $x u'(x)/u(x) \to 1$ as $x \to 0$, so $b^{\mathrm{fix}}_\alpha$ is continuous and $L^{\mathrm{fix}}_\alpha f$ is bounded on $[0, 1]$. As $u$ is twice continuously differentiable with $L_\alpha u = 0$, $u(X_t)$ is a bounded martingale under $\mu$; $X$ is absorbed almost surely and $u(0) = 0$, $u(1) = 1$, so $u(X_t) \to \mathbf{1}_F$ almost surely and $Z_t = u(X_t)/u(p)$ is the density of $\mathbb{Q}$ with respect to $\mu$ on $\mathcal{F}_t$. Hence $M^f_t = f(X_t) - f(X_0) - \int_0^t L^{\mathrm{fix}}_\alpha f(X_s)\, ds$ is a $\mathbb{Q}$-martingale if $Z_t M^f_t$ is a $\mu$-martingale. The product $uf$ is twice continuously differentiable on $\mathbb{R}$, and $L_\alpha(uf) = f L_\alpha u + u L_\alpha f + x(1 - x) u' f' = u\, L^{\mathrm{fix}}_\alpha f$ on $[0, 1]$, both sides vanishing at $0$; so $(uf)(X_t) - (uf)(X_0) - \int_0^t (u L^{\mathrm{fix}}_\alpha f)(X_s)\, ds$ is a $\mu$-martingale. For bounded measurable $\varphi$ and $s \le t$, conditioning on $\mathcal{F}_r$ inside the integral gives $\mathbb{E}_\mu[Z_t \int_s^t \varphi(X_r)\, dr \mid \mathcal{F}_s] = \mathbb{E}_\mu[\int_s^t Z_r \varphi(X_r)\, dr \mid \mathcal{F}_s]$; with $\varphi = L^{\mathrm{fix}}_\alpha f$ and the martingale property of $Z_t f(X_0)$, these combine to the martingale property of $Z_t M^f_t$. No localization is needed, since $u$ and $uf$ are twice continuously differentiable up to the boundary. In the neutral case $x(1 - x) u_0'(x)/u_0(x) = 1 - x$.

## Remarks

This is the generator $\tfrac12 a f'' + (b + a h'/h) f'$ of the process conditioned to hit $1$ before $0$, with $a(x) = x(1 - x)$, $b(x) = \alpha x(1 - x)$ and $h = u_\alpha$, which Durrett obtains from the conditioned transition density $p_t(x, y) h(y)/h(x)$. The [localized h-transform](localized-h-transform-for-nonnegative-harmonic-h.md) reaches the conditioned law through tilts by positive extensions of $u_\alpha$, stopped before $X$ comes close to $0$, and adds that the conditioned process does not hit $0$. For $\alpha \ne 0$, $u_\alpha'(x)/u_\alpha(x) = 2\alpha e^{-2\alpha x}/(1 - e^{-2\alpha x})$, so $b^{\mathrm{fix}}_\alpha(x) = \alpha x(1 - x) \coth(\alpha x)$ on $(0, 1]$, which is even in $\alpha$; this is the drift used for the [conditional sojourn-time symmetry](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/substitutions-and-frequency-spectrum-dynamics/deleterious-substitutions-and-sweeps/conditional-sojourn-symmetry-of-beneficial-and-deleterious-fixations.md) of semidominant fixations. The occupation times of $X$ under $\mathbb{Q}$ are given by [occupation times conditioned on fixation](occupation-times-conditioned-on-fixation.md).

## Sources

- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008), <https://doi.org/10.1007/978-0-387-78168-6>, §7.9, pp. 287–288: the conditioned transition density $\bar p_t(x, y) = p_t(x, y) h(y)/h(x)$ with $h(x) = P_x(T_1 < T_0)$, and (7.52), the generator $\bar L f = \tfrac12 a f'' + (b + a h'/h) f'$ of the process conditioned on fixation; Example 7.28, (7.54), the neutral case $\bar L f = \tfrac12 x(1 - x) f'' + (1 - x) f'$. Additive selection is $a(x) = x(1 - x)$ and $b(x) = \gamma x(1 - x)$ ((7.4) and (7.6)), with $\gamma$ being $\alpha$ here, and $h$ is then the hitting probability (7.21) of Example 7.12, which is $u_\alpha$. Read in the author's copy of the second edition, <https://www.math.duke.edu/~rtd/Gbook/PM4DNA_0317.pdf>, whose chapter page ranges agree with the published edition (Chapter 7, pp. 249–312).
