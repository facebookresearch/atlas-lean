# Time reversal of the frequency path of a new allele

Let $\sigma$ be real and let $X^{\uparrow}$ be a Markov process with continuous paths, $X^{\uparrow}_0 = 0$ and transition semigroup $(\kappa^{\uparrow}_t)_{t \ge 0}$ on $[0, 1]$, the semigroup of the [Wright–Fisher diffusion with genic selection $\sigma$ conditioned never to hit $0$](entrance-law-of-the-wright-fisher-diffusion-from-frequency-zero.md): the frequency path of an allele that starts from frequency $0+$ and is never lost. Fix $x \in (0, 1)$ and let $\Lambda_x = \sup\{t \ge 0 : X^{\uparrow}_t = x\}$ be the time of its last visit to $x$, for which $0 < \Lambda_x < \infty$ almost surely.

Let $X$ be a [solution of the Wright–Fisher martingale problem](../../fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md) with selection coefficient $\sigma$, without mutation, under a probability measure $P_x$ with $X_0 = x$ almost surely, let $\tau$ be its [absorption time](../../fixation-and-absorption-in-the-wright-fisher-dif/absorption-time.md) and let $L = \{\exists t_0,\ \forall t \ge t_0,\ X_t = 0\}$ be the event of loss, which has [positive probability](../../fixation-and-absorption-in-the-wright-fisher-dif/measure-real-loss.md).

Then the path $X^{\uparrow}$ run backwards from its last visit to $x$ is the diffusion started at $x$ and conditioned on loss: the process

$$\bigl(X^{\uparrow}_{(\Lambda_x - t)^+}\bigr)_{t \ge 0}, \qquad (\Lambda_x - t)^+ = \max(\Lambda_x - t, 0),$$

has the law of $(X_t)_{t \ge 0}$ under $P_x(\,\cdot \mid L)$, both as random elements of $C([0, \infty), [0, 1])$. In particular the time $\Lambda_x$ from the origin of the path to its last visit to $x$ has the law of $\tau$ under $P_x(\,\cdot \mid L)$.

## Remarks

The source's claims beyond the statement above. Evans, Shvets and Slatkin take one diffusion with values in $[0, 1]$ and a general drift and infinitesimal variance, and condition it in two ways: $\uparrow$ keeps its path off $0$ (their (8) and (9)), and $\downarrow$ sends it to $0$ ahead of $1$ (their (13)). They say that reversing time turns the second into the first: a $\downarrow$ path from a point $y$, up to its arrival at $0$, becomes an $\uparrow$ path from $0$, cut at its last visit to $y$ (Section 3, the sentence after (13)). For this they cite Williams (1974) (not read; unverified). Both paths are killed at these times, and they do not say in what sense one is the reversal of the other. The equality of laws on $C([0, \infty), [0, 1])$ above, in which both paths stay at $0$ once they reach it, and the bounds $0 < \Lambda_x < \infty$ are this page's formulation of their statement.

Their (13) gives $\downarrow$ the transition kernels $(1 - s(x)/s(1))^{-1}P_t(x, dy)\,(1 - s(y)/s(1))$, with $P_t$ the kernels of the diffusion itself and $s$ its scale function, $s(0) = 0$. With genic selection $s(x)/s(1)$ is [Kimura's fixation probability](../../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation.md) $u_\sigma(x)$, so each factor $1 - s/s(1)$ is a chance of loss, and these are the kernels of $X$ under $P_x(\,\cdot \mid L)$. Durrett conditions on loss with the same two factors (Section 7.9, p. 287).

For $\sigma = 0$, Durrett finds that $\tau$ under $P_x(\,\cdot \mid L)$ has the law of the age of an allele now at frequency $x$, as the frequency at which it arose tends to $0$ (Example 7.29, pp. 290–291); this is stated on the page on the [age of a neutral allele](../neutral-age-as-conditional-loss-time.md). For every $\sigma$, the page on the [age density](age-density-as-an-occupation-density-conditioned-on-loss.md) gives the expected occupation density of $X$ under $P_x(\,\cdot \mid L)$.

Without selection the two drifts are simple: $1 - y$ for $X^{\uparrow}$ at frequency $y$ (Durrett, (7.54), p. 288), and $-y$ for $X$ given loss, the case $\sigma = 0$ of the [Doob h-transform by the probability of loss](conditioned-on-loss-martingale-problem.md), which gives the drift given loss for every $\sigma$. The infinitesimal variance is $y(1 - y)$ for both.

## Depends on

- [Entrance law of the Wright–Fisher diffusion from frequency zero](entrance-law-of-the-wright-fisher-diffusion-from-frequency-zero.md)
- [Martingale problem for the Wright–Fisher diffusion](../../fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md)
- [Absorption time of a frequency path](../../fixation-and-absorption-in-the-wright-fisher-dif/absorption-time.md)
- [Kimura's loss probability, process form](../../fixation-and-absorption-in-the-wright-fisher-dif/measure-real-loss.md)

## Proof depends on

- [Uniqueness for the selection martingale problem by an inverse change of measure](../../wright-fisher-diffusion-with-selection-and-mutat/uniqueness-for-the-selection-martingale-problem.md)
- [Feller semigroup and transition kernels of the Wright–Fisher diffusion with selection](../../construction-and-markov-properties-of-wright-fisher/strong-markov-wright-fisher-with-selection/selection-feller-semigroup-and-transition-kernel.md)
- [Occupation times and mean absorption time conditioned on fixation](../../fixation-and-absorption-in-the-wright-fisher-dif/occupation-times-conditioned-on-fixation.md)

## Expansion

The source gives no proof. A good expansion states three results that a proof of the statement above needs, each on a page of its own with its source:

- a time-reversal theorem for a transient diffusion run backwards from its last visit to a point: the reversed process is Markov, and its transition semigroup is dual to that of the forward process with respect to the occupation measure of the forward process;
- the symmetry of the kernels $\kappa_t$ on $(0, 1)$ with respect to $2e^{2\sigma y}/(y(1 - y))\,dy$, a constant multiple of Durrett's speed measure; his (7.30), p. 273, states it for the transition densities of a general one-dimensional diffusion;
- absorption at $1$ in finite time, almost surely, of $X^{\uparrow}$ started at $0$.

## Related results

- [Williams's path decomposition at the minimum of a regular diffusion](../../../../../Probability/stochastic-calculus/one-dimensional-diffusions/brownian-local-time-and-excursions/williams-path-decomposition-at-the-minimum-of-a-regular-diffusion.md): a regular diffusion split at its overall minimum, a different result that does not reverse the path.

## Sources

- S. N. Evans, Y. Shvets and M. Slatkin, Non-equilibrium theory of the allele frequency spectrum, *Theor. Popul. Biol.* 71 (2007), 109–119, <https://doi.org/10.1016/j.tpb.2006.06.005>: Section 3, (8) and (9), the conditioning that keeps the path off $0$; (13) and the sentence after it, the conditioning that sends it to $0$ ahead of $1$, and the time reversal. Section and equation numbers as in arXiv:q-bio/0604010v2.
- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008), <https://doi.org/10.1007/978-0-387-78168-6>: (7.30), p. 273, the symmetry of the transition densities; Section 7.9, p. 287, the transition density of the paths that are lost; (7.54), p. 288, the drift given fixation without selection; Example 7.29, pp. 290–291, the law of the age without selection. Section, equation and page numbers as in the author's copy of the second edition.
