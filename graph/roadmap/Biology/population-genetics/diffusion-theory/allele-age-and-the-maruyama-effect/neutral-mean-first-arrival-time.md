# Mean first-arrival time of a neutral allele

Let $0 < p < x < 1$, let $X$ be a [solution of the Wright–Fisher martingale problem](../fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md) with $\sigma = 0$ under a probability measure $P_p$ with $X_0 = p$ almost surely, the neutral Wright–Fisher diffusion with time in units of $2N$ generations, and write $T_y = \inf\{t \ge 0 : X_t = y\}$, with $T_y = \infty$ when the frequency never equals $y$. Then the allele reaches frequency $x$ before it is lost with probability

$$P_p(T_x < T_0) = \frac{p}{x},$$

$T_x$, which is finite on the event $\{T_x < T_0\}$, is integrable on it, and the mean first-arrival time at $x$ of an allele that reaches $x$ before it is lost is

$$E_p[T_x \mid T_x < T_0] = 2\Bigl(\frac{1 - x}{x}\log(1 - x) - \frac{1 - p}{p}\log(1 - p)\Bigr),$$

that is, $4N$ times the bracket in generations. As $p \downarrow 0$ it tends to the limit below, for every family of probability measures $P_p$, filtrations and solutions $X^p$ on one measurable space, one for each $0 < p < x$, with $X^p_0 = p$ almost surely:

$$2\Bigl(1 + \frac{1 - x}{x}\log(1 - x)\Bigr).$$

## Sources

- M. Kimura and T. Ohta, The age of a neutral mutant persisting in a finite population, *Genetics* 75 (1973), 199–212, <https://doi.org/10.1093/genetics/75.1.199>: the probability $p/x$ of reaching $x$, (15), (16) and (17), p. 207; Appendix, (A1) and (A2), pp. 211–212; the comparison with the mean age, p. 202, and p. 207 with Figure 4, p. 208.
- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008), <https://doi.org/10.1007/978-0-387-78168-6>: Theorem 7.7 and (7.19), pp. 263–264, the hitting probabilities, and Example 7.11, p. 264, the case of a martingale diffusion. Section, equation and page numbers as in the author's copy of the second edition, <https://www.math.duke.edu/~rtd/Gbook/PM4DNA_0317.pdf>. The integrability of $T_x$ on the event $\{T_x < T_0\}$ is derived here.
