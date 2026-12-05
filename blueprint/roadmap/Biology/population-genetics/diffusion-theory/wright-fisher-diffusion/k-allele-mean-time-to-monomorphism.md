# Mean time to monomorphism in the neutral K-allele diffusion

Let $K \ge 2$, $x \in \Delta_{K-1}$, and let $X$ be the neutral $K$-allele Wright–Fisher diffusion without mutation started at $x$: a process with continuous paths in the simplex $\Delta_{K-1}$ that solves the martingale problem, for test functions $C^2$ on a neighbourhood of the simplex, for the [generator](../wright-fisher-diffusion-with-selection-and-mutat/k-allele-wright-fisher-generator-on-the-simplex.md)

$$L = \frac12 \sum_{i,j=1}^K x_i(\delta_{ij} - x_j)\,\partial_i\partial_j$$

with $X_0 = x$, which [has a solution](../neutral-wright-fisher-martingale-problem/k-allele-realization-solves-the-k-allele-marting.md) and is [unique in law](../neutral-wright-fisher-martingale-problem/uniqueness-in-law-for-the-k-allele-martingale-pr.md), with time in units of the population size in gene copies. Let

$$\tau = \inf\{t \ge 0 : X_t \in \{e_1, \dots, e_K\}\}$$

be the time until only one allele remains. Then $\tau$ is integrable and

$$\mathbb{E}[\tau] = -2\sum_{i=1}^K (1 - x_i)\log(1 - x_i) \qquad (0 \log 0 = 0).$$

## Remarks

For $K = 2$ this is the [Kimura–Ohta mean absorption time](mean-absorption-time.md), $-2\bigl(x_1\log x_1 + (1 - x_1)\log(1 - x_1)\bigr)$, in [process form](../fixation-and-absorption-in-the-wright-fisher-dif/integral-absorption-time.md). In generations, for a population of $N$ gene copies, Ferretti and Ribeca write it as $-2N\sum_i (1 - f_{i,0})\ln(1 - f_{i,0})$, the expected time to fixation of the last surviving allele. Baxter, Blythe and McKane obtain it as the case $r = M - 1$, with $M = K$ alleles, of their mean time to the $r$-th extinction.

## Proof sketch

Ferretti and Ribeca's argument: by the [backward equation](k-allele-monomorphism-time-equation.md), $LT = -1$ for $T(x) = -2\sum_i (1 - x_i)\log(1 - x_i)$ while at least two alleles are present, so the expected decrease of $T(X_t)$ up to $\tau$ is the expected time elapsed, $\mathbb{E}[\tau] = T(x) - \mathbb{E}[T(X_\tau)] = T(x)$, as $T$ vanishes at the vertices. Since $T$ is not $C^2$ near a vertex, the martingale identity is applied with localization. For $0 < \varepsilon < \frac12$, let $\tau_\varepsilon$ be the first time that some frequency reaches $1 - \varepsilon$, the [hitting time of a closed set](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md) and so a stopping time, and let $T_\varepsilon$ be $C^2$ on a neighbourhood of the simplex and equal to $T$ on $\{x \in \mathbb{R}^K : \max_i x_i \le 1 - \varepsilon\}$, where $T$ is smooth. The martingale identity for $T_\varepsilon$, stopped at the bounded time $t \wedge \tau_\varepsilon$ by [optional stopping](../../../../Probability/martingales/stopping-times-and-martingale-problems/bounded-optional-sampling-for-right-continuous-martingales.md), gives $\mathbb{E}[T(X_{t \wedge \tau_\varepsilon})] = T(x) - \mathbb{E}[t \wedge \tau_\varepsilon]$, so $\mathbb{E}[t \wedge \tau_\varepsilon] \le T(x)$, as $T \ge 0$, and $\mathbb{E}[\tau_\varepsilon] \le T(x)$ by monotone convergence as $t \to \infty$; bounded convergence, $T$ being bounded on the simplex, then gives $\mathbb{E}[\tau_\varepsilon] = T(x) - \mathbb{E}[T(X_{\tau_\varepsilon})]$. As $\varepsilon \to 0$, $\tau_\varepsilon$ increases to $\tau$, which is finite almost surely as [one allele is fixed almost surely](k-allele-fixation-probabilities.md), and $T(X_{\tau_\varepsilon}) \to T(X_\tau) = 0$ by continuity, so monotone and bounded convergence give $\mathbb{E}[\tau] = T(x)$. Baxter, Blythe and McKane argue instead from the two-allele case: the probability that only one allele remains at time $t$ is the sum over $i$ of the probability $f_1(x_i, t)$ that allele $i$, pooled against the rest, is fixed by time $t$, and $\int_0^\infty t\,\partial_t f_1(x_i, t)\,dt$, the expectation of the fixation time of allele $i$ restricted to the event that it is fixed, is the two-allele value $-2(1 - x_i)\log(1 - x_i)$.

## Depends on

- [Generator of the K-allele Wright–Fisher diffusion with mutation and genic selection](../wright-fisher-diffusion-with-selection-and-mutat/k-allele-wright-fisher-generator-on-the-simplex.md)
- [The K-allele realization solves the K-allele martingale problem](../neutral-wright-fisher-martingale-problem/k-allele-realization-solves-the-k-allele-marting.md)
- [Uniqueness in law for the K-allele martingale problem with a general bounded mutation matrix](../neutral-wright-fisher-martingale-problem/uniqueness-in-law-for-the-k-allele-martingale-pr.md)

## Proof depends on

- [The mean time to monomorphism solves the neutral K-allele backward equation](k-allele-monomorphism-time-equation.md)
- [Fixation probabilities in the neutral K-allele diffusion](k-allele-fixation-probabilities.md)
- [Optional stopping for right-continuous martingales](../../../../Probability/martingales/stopping-times-and-martingale-problems/bounded-optional-sampling-for-right-continuous-martingales.md)
- [Hitting times of closed sets by continuous adapted processes are stopping times](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md)

## Sources

- L. Ferretti and P. Ribeca, "Allelic entropy and times until loss or fixation of neutral polymorphisms", *Genes* 14 (2023), 1751, <https://doi.org/10.3390/genes14091751>: Eq. (12) and the derivation from Eq. (14) (Section 2.1.3, pp. 3–4), Eq. (30) (Section 3.1, p. 6), and the finiteness of the expected fixation time (proof of Theorem 1, p. 5).
- G. J. Baxter, R. A. Blythe and A. J. McKane, "Exact solution of the multi-allelic diffusion model", *Mathematical Biosciences* 209 (2007), 124–170, <https://doi.org/10.1016/j.mbs.2007.01.001>. Section, equation and page numbers as in arXiv:q-bio/0508045v1, <https://arxiv.org/abs/q-bio/0508045v1>: the mean time to the $r$-th extinction, Eq. (44) (Section 2.4.1, p. 16), with $r = M - 1$, derived as Eq. (117) from Eqs. (111)–(116) (Section 4.1, pp. 32–34); the two-allele case is Eq. (43) (p. 15).
