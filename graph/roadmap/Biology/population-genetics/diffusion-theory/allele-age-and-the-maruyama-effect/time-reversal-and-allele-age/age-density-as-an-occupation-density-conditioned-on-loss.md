# Age density as an occupation density conditioned on loss

Let $\sigma$ be real, $(\mathcal{F}_t)_{t \ge 0}$ a filtration, $\mu$ a probability measure and $(X_t)_{t \ge 0}$ a [solution of the Wright–Fisher martingale problem](../../fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md) with selection coefficient $\sigma$, without mutation, with respect to $(\mathcal{F}_t)$ and $\mu$, with $X_0 = x \in (0, 1)$ almost surely. Let $\tau$ be the [absorption time](../../fixation-and-absorption-in-the-wright-fisher-dif/absorption-time.md) of $X$ and $L = \{\exists t_0,\ \forall t \ge t_0,\ X_t = 0\}$ the event of loss, whose probability is [$1 - u_\sigma(x) > 0$](../../fixation-and-absorption-in-the-wright-fisher-dif/measure-real-loss.md) with $u_\sigma$ [Kimura's fixation probability](../../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation.md), and write $\mathbb{E}_\mu[\,\cdot \mid L] = \mathbb{E}_\mu[\,\cdot\, \mathbf{1}_L]/(1 - u_\sigma(x))$. Then for every bounded Borel function $g : [0, 1] \to \mathbb{R}$, the integral $\int_0^\tau g(X_t)\, dt$ is integrable and

$$\mathbb{E}_\mu\Bigl[\int_0^\tau g(X_t)\, dt \Bigm| L\Bigr] = \int_0^x \Psi_1^\sigma(y)\, g(y)\, dy + \int_x^1 \Psi_2^\sigma(x, y)\, g(y)\, dy,$$

where $\Psi_1^\sigma$ and $\Psi_2^\sigma$ are the closed forms of the conditional sojourn density [below](../maruyama-below.md) and [above](../maruyama-above.md) the current frequency $x$, and the unit of time is $2N$ generations. So the density whose integral is the [mean age](../mean-age.md) $a_\sigma(x)$ of an allele at frequency $x$ is the Lebesgue density of the expected occupation measure of $X$ before absorption, under the law conditioned on loss. In particular, with $g = 1$, the mean age is the conditional mean time to loss:

$$\mathbb{E}_\mu[\tau \mid L] = a_\sigma(x).$$

In the neutral case $\sigma = 0$ the density is $2$ at the frequencies $y < x$ and $2x(1 - y)/((1 - x)y)$ at the frequencies $y > x$.

## Remarks

The source's claims beyond the statement above. Take a one-dimensional diffusion with infinitesimal variance $a$, let $\varphi$ be the scale function that runs from $\varphi(0) = 0$ to $\varphi(1) = 1$, and put $m = 1/(a\varphi')$. Durrett's Green's function given loss measures how long the paths from $x$ that end at $0$ are expected to stay near a level $y$. It is $2\varphi(y)(1 - \varphi(y))\,m(y)$ for $y \le x$ and $2\varphi(x)(1 - \varphi(y))^2m(y)/(1 - \varphi(x))$ for $y \ge x$ (Example 7.31, pp. 292–293, the two-branch form at the top of p. 293). With genic selection $\varphi = u_\sigma$ and $a(y) = y(1 - y)$, and the two branches become $\Psi_1^\sigma(y)$ and $\Psi_2^\sigma(x, y)$, as the pages for the levels [below](../maruyama-below-eq.md) and [above](../maruyama-above-eq.md) $x$ write them through $u_\sigma$. What he calls $\gamma$ in the additive case is $\sigma$ here (Example 7.12, p. 265). For a general one-dimensional diffusion, the occupation density given loss is clause 2 of [A one-dimensional diffusion conditioned on loss](../diffusion-conditioned-on-loss.md).

Maruyama computes a mean age from the density $p(t, x, y)$ for the allele frequency to go from $x$ to $y$ in time $t$; in his notation $y$, not $x$, is the current frequency. With $B(x, y) = \int_0^\infty t\,p(t, x, y)\,dt$ and $\phi(x, y) = \int_0^\infty p(t, x, y)\,dt$ (pp. 137–138), the mean age at $y$ is $B(1/(2N), y)/\phi(1/(2N), y)$, the mean of $t$ under the weight $p(t, 1/(2N), y)$, with $1/(2N)$ the frequency of a new allele. The mean is taken in a stationary population, over a large number of loci that behave alike (p. 139). When selection is additive and later mutation is ignored, his mean age before fixation is an even function of the selection coefficient (p. 142); compare the [symmetry of the mean age](../mean-age-neg.md). It comes from his equation (13), p. 142 (not read; unverified), which is not compared here with the density above.

For $0 < y < 1$ and $0 < p \le \min(x, y)$, the [algebraic conditional-density formula](../age-density.md) $\Psi_\sigma(p, x; y)$ agrees with the density above: with $\Psi_1^\sigma(y)$ [below](../age-density-of-le-of-le.md) $x$ and with $\Psi_2^\sigma(x, y)$ [above](../age-density-of-le-of-ge.md) $x$. For $\sigma = 0$ the conditional mean time to loss is the [mean age of a neutral allele](../mean-age-zero.md), which Durrett computes in Example 7.29 (pp. 290–291).

## Depends on

- [Martingale problem for the Wright–Fisher diffusion](../../fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md)
- [Absorption time of a frequency path](../../fixation-and-absorption-in-the-wright-fisher-dif/absorption-time.md)
- [Kimura's loss probability, process form](../../fixation-and-absorption-in-the-wright-fisher-dif/measure-real-loss.md)
- [Kimura's fixation probability](../../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation.md)
- [Closed-form sojourn density below the current frequency](../maruyama-below.md)
- [Closed-form sojourn density above the current frequency](../maruyama-above.md)
- [Mean age of an allele at a given frequency](../mean-age.md)

## Proof depends on

- [Occupation-time formula for the Wright–Fisher diffusion with selection](../../sojourn-times-of-the-wright-fisher-diffusion/occupation-time-formula-under-selection.md)
- [Sojourn density below the current frequency via fixation probability](../maruyama-below-eq.md)
- [Sojourn density above the current frequency via fixation probability](../maruyama-above-eq.md)
- [Kimura's fixation probability is twice continuously differentiable](../../fixation-and-absorption-in-the-wright-fisher-dif/cont-diff-kimura-fixation.md)
- [Kimura's fixation probability solves the backward equation](../../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/generator-kimura-fixation.md)
- [Strict monotonicity of Kimura's fixation probability](../../fixation-and-absorption-in-the-wright-fisher-dif/strict-mono-kimura-fixation.md)
- [Kimura's fixation probability vanishes at frequency zero](../../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation-zero-right.md)
- [Kimura's fixation probability equals one at frequency one](../../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation-one-right.md)
- [Absorption in finite time](../../fixation-and-absorption-in-the-wright-fisher-dif/ae-exists-absorbed.md)
- [Hitting times of closed sets by continuous adapted processes are stopping times](../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md)

## Sources

- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008), <https://doi.org/10.1007/978-0-387-78168-6>: Example 7.31, pp. 292–293, the two-branch form at the top of p. 293, the Green's function given loss; Section 7.9, (7.51), p. 288, how conditioning changes a Green's function; Theorem 7.6, p. 263, the bound on the mean exit time; Theorem 7.12, p. 274, and Section 7.7, p. 277, the Green's function as an occupation density; Theorem 7.16, (7.34), p. 277, its form in scale and speed; Example 7.12, p. 265, additive selection; Example 7.29, pp. 290–291, the mean age without selection. Section, equation and page numbers as in the author's copy of the second edition.
- T. Maruyama, "The age of an allele in a finite population", *Genetical Research* 23 (1974), 137–143, <https://doi.org/10.1017/S0016672300014750>: pp. 137–139, the functions $B$ and $\phi$ and the mean age as their ratio; the text after equation (13), p. 142, the sign symmetry of the pre-fixation mean age.
