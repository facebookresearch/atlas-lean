# The Poisson random field as the large-population limit of the stationary field

Let $\gamma$ be real and $\nu > 0$, and for every integer $M \ge 2$ let $\mathcal{X}^M$ be the [stationary field of immigrating Wright–Fisher diffusions](stationary-poisson-random-field.md) at a fixed time $t > 0$, of a population of $M$ gene copies, with selection $\gamma$ and new mutations at expected rate $\nu$ per generation entering at frequency $1/M$, and $\Lambda_M(dy) = M\nu\,\Psi_\gamma(1/M, y)\,dy$ its intensity on $(0, 1)$, where $\Psi_\gamma$ is the [sojourn density](../../allele-age-and-the-maruyama-effect/selection-green.md). Let $f$ be measurable and bounded on $(0, 1)$ with $\int_0^1 |f(y)|/y\,dy < \infty$. Then, as $M \to \infty$,

$$\int f\,d\Lambda_M \to \nu\,\omega_\gamma\int_0^1 f(y)\,\pi_\gamma(y)\,dy,$$

and $\int f\,d\mathcal{X}^M$ converges in distribution to a random variable $Z_f$ with

$$\mathbb{E}e^{\alpha Z_f} = \exp\Bigl(\nu\,\omega_\gamma\int_0^1 \bigl(e^{\alpha f(y)} - 1\bigr)\,\pi_\gamma(y)\,dy\Bigr) \quad \text{for every real } \alpha,$$

the law of $\int f\,dN$ for a Poisson random measure $N$ on $(0, 1)$ with intensity $\nu\,\omega_\gamma\,\pi_\gamma(y)\,dy$. Here $\omega_\gamma = K_\gamma$ is the [slope constant](../../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-slope.md) and $\pi_\gamma$ the [kernel of Kaj and Mugal](../afs-kernel.md).

## Remarks

Kaj and Mugal's class $\mathcal{F}_0$ of test functions, bounded $f$ on $[0, 1]$ with $f(0) = f(1) = 0$ and $\int_0^1 |f(y)|/y\,dy < \infty$, gives the functions $f$ above on $(0, 1)$.

Sawyer and Hartl prove the convergence of the expected numbers at equilibrium for independent Markov chains on $\{0, 1/N, \ldots, 1\}$ started at $1/N$, a new one beginning with probability $v_N$ in each time step, such as haploid Wright–Fisher chains with selection, for $f$ continuous on $[0, 1]$ and zero near $0$ (their Theorem 1, (35)), and state that the limiting frequencies form a Poisson random field (pp. 1173–1174). Durrett obtains the site frequency spectrum $\theta f(y)$, with $f$ given for additive selection by his (7.61), by introducing mutations at a frequency $\delta$, at a rate proportional to the inverse of the scale function at $\delta$, and letting $\delta \to 0$ (proof of his Theorem 7.20, (7.59), and Example 7.38).

## Proof sketch

This sketch is the page's own, filling in Kaj and Mugal's outline (their (5) and Section 2.4). Since $M\,u_\gamma(1/M) \to K_\gamma$ ([scaled new-mutant limit](../../fixation-and-absorption-in-the-wright-fisher-dif/tendsto-nat-cast-mul-one-div-of-kimura-f.md)), the closed form of $\Psi_\gamma$ gives $M\,\Psi_\gamma(1/M, y) \to \omega_\gamma\pi_\gamma(y)$ for each $y \in (0, 1)$, the limit (5) of Kaj and Mugal; and $M\,\Psi_\gamma(1/M, y) \le C/y$ for all $M$ and $y$, with $C$ depending only on $\gamma$, so dominated convergence gives the limit of $\int f\,d\Lambda_M$. The same limit applied to $e^{\alpha f} - 1$, which is bounded by a multiple of $|f|$, and the Laplace transform of the [stationary field](stationary-poisson-random-field.md) give the convergence of the Laplace transforms; with $i\alpha$ in place of $\alpha$ they give that of the characteristic functions, and [Lévy's continuity theorem](../../../../../Probability/characteristic-functions/levy-continuity-theorem/levy-continuity-of-char-fun.md) gives the convergence in distribution.

## Expansion

Derived here; no cited source states the following.

- The condition on $f$ holds for every bounded measurable function that vanishes near $0$. Without it the limit can be infinite, as the limiting intensity has infinite mass near $0$: $\pi_0(y) = 2/y$, and $\pi_\gamma(y) \sim (1 - e^{-2\gamma})/(\gamma y)$ as $y \downarrow 0$ for $\gamma \ne 0$.
- Since $\omega_\gamma\pi_\gamma(y) = 2u_\gamma(1 - y)/(y(1 - y))$, with [Kimura's fixation probability](../../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation.md) $u_\gamma$, the limiting intensity is $\varphi_{2\nu,\gamma}(y)\,dy$, the [Sawyer–Hartl density](../prf-density.md) with $\theta = 2\nu$; for a diploid population of $N$ individuals, $M = 2N$, $\nu = 2Nu$ and $\gamma = 2Ns$, so $\theta = 4Nu$ and $\gamma = \sigma$. Integrating the binomial sampling probabilities against it gives the [expected site frequency spectrum](../expected-sfs.md). It is also Durrett's site frequency spectrum $\theta f(y)$ of (7.59) and (7.61) with $\theta = 2\nu$.

## Depends on

- [Stationary field of immigrating Wright–Fisher diffusions](stationary-poisson-random-field.md)
- [Slope constant of Kimura's fixation probability](../../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-slope.md)
- [Afs Kernel](../afs-kernel.md)
- [Sojourn density of the Wright–Fisher diffusion with selection](../../allele-age-and-the-maruyama-effect/selection-green.md)

## Proof depends on

- [Scaled new-mutant limit at fixed α, closed-form version](../../fixation-and-absorption-in-the-wright-fisher-dif/tendsto-nat-cast-mul-one-div-of-kimura-f.md)
- [Lévy's continuity theorem](../../../../../Probability/characteristic-functions/levy-continuity-theorem/levy-continuity-of-char-fun.md)

## Sources

- I. Kaj and C. F. Mugal, The non-equilibrium allele frequency spectrum in a Poisson random field framework, *Theor. Popul. Biol.* 111 (2016), 51–64, <https://doi.org/10.1016/j.tpb.2016.06.003>. Section, equation and page numbers as in arXiv:1512.04925v1, <https://arxiv.org/abs/1512.04925v1>: $\omega_\gamma$, (2), p. 7; $\pi_\gamma$, the class $\mathcal{F}_0$ and the limit (5), pp. 8–9; the limit of the stationary version and (6), Section 2.4, p. 11. Section numbers agree with the published version's table of contents; its equation and page numbers were not checked.
- S. A. Sawyer and D. L. Hartl, Population genetics of polymorphism and divergence, *Genetics* 132 (1992), 1161–1176, <https://doi.org/10.1093/genetics/132.4.1161>: the model of the derivations, (32)–(34), p. 1172; Theorem 1, (35), p. 1173; the Poisson random field, pp. 1173–1174.
- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008), <https://doi.org/10.1007/978-0-387-78168-6>: §7.11, Theorem 7.20 and its proof, (7.59), p. 298, and Example 7.38, (7.61), p. 299. Read in the author's copy of the second edition, <https://www.math.duke.edu/~rtd/Gbook/PM4DNA_0317.pdf>, whose chapter and page numbers match the published edition.
