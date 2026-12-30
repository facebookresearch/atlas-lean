# Doob h-transform: the Wright–Fisher diffusion conditioned on loss

Let $\sigma$ be real, $(\mathcal{F}_t)_{t \ge 0}$ a filtration, $\mu$ a probability measure and $(X_t)_{t \ge 0}$ a [solution of the Wright–Fisher martingale problem](../../fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md) with selection coefficient $\sigma$, without mutation, with respect to $(\mathcal{F}_t)$ and $\mu$, with $X_0 = x \in (0, 1)$ almost surely. Let $L = \{\exists t_0,\ \forall t \ge t_0,\ X_t = 0\}$ be the event of loss, whose probability is [$1 - u_\sigma(x) > 0$](../../fixation-and-absorption-in-the-wright-fisher-dif/measure-real-loss.md), and let $\mathbb{Q} = \mu(\,\cdot \mid L) = \mu(\,\cdot \cap L)/(1 - u_\sigma(x))$. Let

$$b^{\mathrm{loss}}_\sigma(y) = \sigma y(1 - y) - y(1 - y)\,\frac{u_\sigma'(y)}{1 - u_\sigma(y)} \quad (0 \le y < 1), \qquad b^{\mathrm{loss}}_\sigma(1) = -1,$$

where $u_\sigma$ is [Kimura's fixation probability](../../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation.md) as a function; $b^{\mathrm{loss}}_\sigma$ is continuous on $[0, 1]$. Then for every twice continuously differentiable $f : \mathbb{R} \to \mathbb{R}$, the process

$$f(X_t) - f(X_0) - \int_0^t L^{\mathrm{loss}}_\sigma f(X_s)\, ds, \qquad L^{\mathrm{loss}}_\sigma f(y) = \tfrac12 y(1 - y) f''(y) + b^{\mathrm{loss}}_\sigma(y) f'(y),$$

is an $(\mathcal{F}_t)$-martingale under $\mathbb{Q}$: under the law conditioned on loss, $X$ solves the martingale problem for $L^{\mathrm{loss}}_\sigma$ with these test functions. In the neutral case $\sigma = 0$, $u_0(y) = y$ and $b^{\mathrm{loss}}_0(y) = -y$, so the neutral diffusion conditioned on loss has the generator $\frac12 y(1 - y)f''(y) - yf'(y)$. The unit of time is $2N$ generations.

## Remarks

The source's claims beyond the statement above. Take a diffusion with drift $b$ and infinitesimal variance $a$, and let $h(x)$ be the chance that its path from $x$ ends in fixation. To keep only the paths that fix, Durrett weights the transition density from $x$ to $y$ by $h(y)/h(x)$; with the chance of loss as $h$, this weight serves equally for the paths that are lost (Section 7.9, p. 287). Either way $a$ stays as it was, and the drift gains the term $ah'/h$ ((7.52), p. 288). For $a(y) = y(1 - y)$, $b(y) = \sigma y(1 - y)$ and $h = 1 - u_\sigma$ the new drift is $b^{\mathrm{loss}}_\sigma(y)$ at every frequency $0 < y < 1$. What he calls $\gamma$ in the additive case is $\sigma$ here (Example 7.12, p. 265).

The page on [a one-dimensional diffusion conditioned on loss](../diffusion-conditioned-on-loss.md) gives the generator for general coefficients and test functions with compact support in $(0, 1)$, and the drift $-y$ in the neutral case; here the test functions are twice continuously differentiable up to $0$ and $1$. The counterpart for the other endpoint is the [diffusion conditioned on fixation](../../fixation-and-absorption-in-the-wright-fisher-dif/conditioned-on-fixation-martingale-problem.md). This page is the mirror image of that one: $1 - X$ solves the martingale problem with coefficient $-\sigma$, and loss of $X$ is fixation of $1 - X$. By the [time reversal of the frequency path of a new allele](time-reversal-of-the-frequency-path-of-a-new-allele.md), the process on this page is that path run backwards from its last visit to $x$.

## Depends on

- [Martingale problem for the Wright–Fisher diffusion](../../fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md)
- [Kimura's loss probability, process form](../../fixation-and-absorption-in-the-wright-fisher-dif/measure-real-loss.md)
- [Kimura's fixation probability](../../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation.md)

## Proof depends on

- [Reflecting a Wright–Fisher solution negates the selection coefficient](../../fixation-and-absorption-in-the-wright-fisher-dif/one-sub.md), for $1-X$
- [Doob h-transform: the Wright–Fisher diffusion conditioned on fixation](../../fixation-and-absorption-in-the-wright-fisher-dif/conditioned-on-fixation-martingale-problem.md), applied to $1-X$ with the coefficient $-\sigma$
- [The drift conditioned on loss is the reflected drift conditioned on fixation](loss-drift-as-reflected-fixation-drift.md), for the generator and the continuity of $b^{\mathrm{loss}}_\sigma$
- [Kimura's loss probability, process form](../../fixation-and-absorption-in-the-wright-fisher-dif/measure-real-loss.md), for the probability of the conditioning event
- [Neutral fixation probability equals the initial frequency](../../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation-neutral.md), for the neutral case
- [Absorption in finite time](../../fixation-and-absorption-in-the-wright-fisher-dif/ae-exists-absorbed.md)

## Expansion

The three pieces that a direct proof needs, the continuous extension of the drift at $1$, the density process $h(X_t)/h(x)$ with $h=1-u_\sigma$ and the change of measure, are not needed separately: the [reflection identity for the drifts](loss-drift-as-reflected-fixation-drift.md) gives the first, and the [diffusion conditioned on fixation](../../fixation-and-absorption-in-the-wright-fisher-dif/conditioned-on-fixation-martingale-problem.md), applied to $1-X$, carries out the other two. No further steps need pages.

## Sources

- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008), <https://doi.org/10.1007/978-0-387-78168-6>: Section 7.9, p. 287, how to condition on fixation or on loss; (7.52), p. 288, the drift that the conditioning adds, at interior frequencies; Example 7.12, p. 265, additive selection. Section, equation and page numbers as in the author's copy of the second edition. Durrett supplies the conditioning convention and the generator inside $(0, 1)$. The martingale assertion for all $C^2(\mathbb{R})$ test functions in the original filtration, including the continuous extension of the drift at $1$ ($b^{\mathrm{loss}}_\sigma(1) = -1$), is derived here.
