# Mean first-arrival time of a neutral allele

Let $0 < p < x < 1$, let $X$ be a [solution of the Wright–Fisher martingale problem](../fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md) with $\sigma = 0$ under a probability measure $P_p$ with $X_0 = p$ almost surely, the neutral Wright–Fisher diffusion with time in units of $2N$ generations, and write $T_y = \inf\{t \ge 0 : X_t = y\}$. Then the allele reaches frequency $x$ before it is lost with probability

$$P_p(T_x < T_0) = \frac{p}{x},$$

$T_x$ is integrable on the event $\{T_x < T_0\}$, and the mean first-arrival time at $x$ of an allele that reaches $x$ before it is lost is

$$E_p[T_x \mid T_x < T_0] = 2\Bigl(\frac{1 - x}{x}\log(1 - x) - \frac{1 - p}{p}\log(1 - p)\Bigr),$$

that is, $4N$ times the bracket in generations. As $p \downarrow 0$ it tends to

$$2\Bigl(1 + \frac{1 - x}{x}\log(1 - x)\Bigr).$$

## Depends on

- [Martingale problem for the Wright–Fisher diffusion](../fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md)

## Proof depends on

- [Absorption in finite time](../fixation-and-absorption-in-the-wright-fisher-dif/ae-exists-absorbed.md)
- [Hitting times of closed sets by continuous adapted processes are stopping times](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md)
- [The neutral allele frequency is a martingale](../construction-and-markov-properties-of-wright-fisher/absorption-of-the-neutral-wright-fisher-martinga/martingale-of-neutral.md)
- [Optional stopping theorem in continuous time](../../../../Probability/martingales/optional-stopping-theorem/stopped-value-ae-eq-cond-exp-of-le-of-co.md)
- [Uniqueness in law for the neutral Wright–Fisher martingale problem](../construction-and-markov-properties-of-wright-fisher/neutral-wright-fisher-martingale-problem/uniqueness-in-law-for-the-neutral-martingale-pro.md)
- [Whole-path strong Markov property of the neutral realization](../construction-and-markov-properties-of-wright-fisher/strong-markov-property-of-the-wright-fisher-diff/cond-exp-modified-state-path-stopped-val.md)

## Sources

- M. Kimura and T. Ohta, The age of a neutral mutant persisting in a finite population, *Genetics* 75 (1973), 199–212, <https://doi.org/10.1093/genetics/75.1.199>: the probability $p/x$ of reaching $x$, (15), (16) and (17), p. 207; Appendix, (A1) and (A2), pp. 211–212; the comparison with the mean age, p. 202, and p. 207 with Figure 4, p. 208.
- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008), <https://doi.org/10.1007/978-0-387-78168-6>: Theorem 7.7 and (7.19), pp. 263–264, the hitting probabilities, and Example 7.11, p. 264, the case of a martingale diffusion. Section, equation and page numbers as in the author's copy of the second edition, <https://www.math.duke.edu/~rtd/Gbook/PM4DNA_0317.pdf>.
