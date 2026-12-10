# Mean first-arrival time of a neutral allele

Let $0 < p < x < 1$, let $X$ be a [solution of the Wright–Fisher martingale problem](../fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md) with $\sigma = 0$ under a probability measure $P_p$ with $X_0 = p$ almost surely, the neutral Wright–Fisher diffusion with time in units of $2N$ generations, and write $T_y = \inf\{t \ge 0 : X_t = y\}$. Then the allele reaches frequency $x$ before it is lost with probability

$$P_p(T_x < T_0) = \frac{p}{x},$$

$T_x$ is integrable on the event $\{T_x < T_0\}$, and the mean first-arrival time at $x$ of an allele that reaches $x$ before it is lost is

$$E_p[T_x \mid T_x < T_0] = 2\Bigl(\frac{1 - x}{x}\log(1 - x) - \frac{1 - p}{p}\log(1 - p)\Bigr),$$

that is, $4N$ times the bracket in generations. As $p \downarrow 0$ it tends to

$$2\Bigl(1 + \frac{1 - x}{x}\log(1 - x)\Bigr).$$

## Remarks

Kimura and Ohta obtain the mean first-arrival time as (A2), the neutral case of their general formula (A1), which also holds with selection (p. 207). The conditioning on $\{T_x < T_0\}$ is not written in the source; it is implicit in their description of the first-arrival time as the mean number of generations until an allele "happens to reach" $x$ for the first time, starting from the lower frequency $p$ (p. 202), an event of probability $p/x$ (p. 207). They state the limit $p \to 0$ as (16). At $x = 1$ their (A1) reduces to the mean time until fixation (p. 212).

Kimura and Ohta compare the mean first-arrival time with the mean age (p. 202, and p. 207 with Figure 4). The first-arrival time follows an allele forward from frequency $p$ until it first reaches $x$; the [age of an allele observed at frequency $x$](neutral-age-as-conditional-loss-time.md) looks back to its origin. At $x = 1/10$ they find the [mean age of a neutral allele](mean-age-zero.md) about five times the mean first-arrival time from a very low frequency (p. 207).

## Proof sketch

This argument is the page's own; Kimura and Ohta state (A1) without its derivation. Since $x < 1$ and the paths are continuous, $T = T_x \wedge T_0$ is at most the absorption time, which is finite almost surely by [absorption in finite time](../fixation-and-absorption-in-the-wright-fisher-dif/ae-exists-absorbed.md), and $X_T \in \{0, x\}$; $T$ is a stopping time as the [hitting time of a closed set](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md). The [neutral frequency is a martingale](../absorption-of-the-neutral-wright-fisher-martinga/martingale-of-neutral.md), so [optional stopping](../../../../Probability/martingales/optional-stopping-theorem/stopped-value-ae-eq-cond-exp-of-le-of-co.md) at $t \wedge T$ and bounded convergence as $t \to \infty$ give $p = E_p[X_T] = x\,P_p(T_x < T_0)$. By the Markov property at time $s$, on $\{s < T\}$ the conditional probability of $\{T_x < T_0\}$ given the path up to $s$ is $X_s/x$, so

$$E_p[T;\ T_x < T_0] = E_p\int_0^T \frac{X_s}{x}\,ds.$$

The function $w(y) = \frac{2}{x}\bigl(\frac{y}{x}((1 - x)\log(1 - x) + x) - (1 - y)\log(1 - y) - y\bigr)$ vanishes at $0$ and $x$ and satisfies $\frac12y(1 - y)w''(y) = -y/x$ on $[0, x]$. Applying the martingale problem to a twice continuously differentiable function equal to $w$ on $[0, x]$, stopped at $t \wedge T$, and letting $t \to \infty$ by monotone and bounded convergence gives $E_p\int_0^T X_s/x\,ds = w(p) - E_p[w(X_T)] = w(p)$, which is finite; dividing by $p/x$ gives the display. By [uniqueness in law](../neutral-wright-fisher-martingale-problem/uniqueness-in-law-for-the-neutral-martingale-pro.md) the Markov step may be taken for the continuous realization, whose [whole-path Markov property](../strong-markov-property-of-the-wright-fisher-diff/cond-exp-modified-state-path-stopped-val.md) at the deterministic time $s$ gives it.

## Expansion

Derived here; no cited source states the following.

- In Kimura and Ohta's (A1), $G$ is the derivative of a scale function, so $u_x(p) = \int_0^p G(\xi)\,d\xi \big/ \int_0^x G(\xi)\,d\xi$ is the probability of reaching $x$ before $0$, and (A1) is $E_p[T_x;\ T_x < T_0]/u_x(p)$ written with the Green's function of the diffusion stopped at $0$ and $x$: the mean time to reach $x$ given that $x$ is reached before loss.
- For small $x$, $1 + \frac{1 - x}{x}\log(1 - x) = \frac x2 + O(x^2)$, so the limit as $p \downarrow 0$ is about $x$ in units of $2N$ generations, that is $2Nx$ generations; Kimura and Ohta's (17) prints $4N_ex$, twice this value.
- As $x \uparrow 1$ the mean first-arrival time tends to the [neutral conditional mean time to fixation](../selection-duality-and-general-one-dimensional-di/neutral-fixation-time.md) $-2(1 - p)\log(1 - p)/p$.
- At $x = 1/10$ the limit as $p \downarrow 0$ is $0.104$ in units of $2N$ generations, or $0.207N$ generations, and the mean age is $0.512$, or $1.02N$ generations, $4.9$ times as large.

## Depends on

- [Martingale problem for the Wright–Fisher diffusion](../fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md)

## Proof depends on

- [Absorption in finite time](../fixation-and-absorption-in-the-wright-fisher-dif/ae-exists-absorbed.md)
- [Hitting times of closed sets by continuous adapted processes are stopping times](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md)
- [The neutral allele frequency is a martingale](../absorption-of-the-neutral-wright-fisher-martinga/martingale-of-neutral.md)
- [Optional stopping theorem in continuous time](../../../../Probability/martingales/optional-stopping-theorem/stopped-value-ae-eq-cond-exp-of-le-of-co.md)
- [Uniqueness in law for the neutral Wright–Fisher martingale problem](../neutral-wright-fisher-martingale-problem/uniqueness-in-law-for-the-neutral-martingale-pro.md)
- [Whole-path strong Markov property of the neutral realization](../strong-markov-property-of-the-wright-fisher-diff/cond-exp-modified-state-path-stopped-val.md)

## Sources

- M. Kimura and T. Ohta, The age of a neutral mutant persisting in a finite population, *Genetics* 75 (1973), 199–212, <https://doi.org/10.1093/genetics/75.1.199>: the probability $p/x$ of reaching $x$, (15), (16) and (17), p. 207; Appendix, (A1) and (A2), pp. 211–212; the comparison with the mean age, p. 202, and p. 207 with Figure 4, p. 208.
- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008), <https://doi.org/10.1007/978-0-387-78168-6>: Theorem 7.7 and (7.19), pp. 263–264, the hitting probabilities, and Example 7.11, p. 264, the case of a martingale diffusion. Section, equation and page numbers as in the author's copy of the second edition, <https://www.math.duke.edu/~rtd/Gbook/PM4DNA_0317.pdf>.
