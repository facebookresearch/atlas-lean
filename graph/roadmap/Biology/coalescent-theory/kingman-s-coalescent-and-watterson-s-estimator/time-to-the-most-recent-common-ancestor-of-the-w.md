# Time to the most recent common ancestor of the whole population under Kingman’s coalescent

Let $(T_k)_{k \ge 2}$ be independent random variables on one probability space with
$T_k \sim \mathrm{Exp}\binom k2$, and put $T_{\mathrm{MRCA},n} = \sum_{k=2}^n T_k$, so that each
$(T_k)_{2 \le k \le n}$ is a [family of Kingman holding times](kingman-times.md). Then
$T_{\mathrm{MRCA},n}$ increases almost surely to $T_\infty = \sum_{k \ge 2} T_k < \infty$, and

$$\mathbb E\, T_\infty = 2, \qquad \operatorname{Var} T_\infty = \frac{4\pi^2}{3} - 12 \approx 1.1595 .$$

Indeed $\mathbb E\, T_{\mathrm{MRCA},n} = 2(1 - 1/n)$ and
$\operatorname{Var} T_{\mathrm{MRCA},n} = \sum_{k=2}^n \binom k2^{-2}$, and
$\sum_{k \ge 2} \binom k2^{-2} = 4 \sum_{k \ge 2} \bigl(\tfrac{1}{k-1} - \tfrac1k\bigr)^2 = 4\bigl(2\zeta(2) - 3\bigr) = \tfrac{4\pi^2}{3} - 12$.
The common probability space matters: for independent families of holding times chosen separately for
$n = 2$ and $n = 3$, $\mathbb P(T_{\mathrm{MRCA},3} < T_{\mathrm{MRCA},2}) = 3/8 > 0$, so separate finite-sample instances do not imply a nondecreasing coupling. Indeed this probability is $E[e^{-(T_2^{(3)}+T_3^{(3)})}]=(1/2)(3/4)$ when the two families are independent. The
law of $T_\infty$ is the law of the time until [Kingman's coalescent on $\mathbb N$](../partition-valued-kingman-coalescent/kingman-s-coalescent-comes-down-from-infinity.md) has one
block.

## Depends on

- [Kingman holding times](kingman-times.md)
- [Time to the most recent common ancestor of a finite sample](tmrca.md)
- [Kingman's coalescent on $\mathbb N$ and its finite restrictions](../partition-valued-kingman-coalescent/kingman-coalescent-on-n-as-a-time-indexed-cadlag.md)

## Proof depends on

- [Almost sure nonnegativity of an exponential random variable](../site-frequency-spectrum/poisson-mutation-on-the-kingman-genealogy/ae-nonneg-of-has-law-exp-measure.md)
- [Square integrability of the holding times](mem-lp-t.md)
- [Expected time to the most recent common ancestor](integral-tmrca.md)
- [Variance of the time to the most recent common ancestor](variance-tmrca.md)
- [Monotone convergence of integrals of nonnegative functions](../../../MeasureTheory/integration/monotone-convergence-theorem/lintegral-i-sup.md)
- [Almost everywhere finiteness of a nonnegative function with finite integral](../../../Probability/concentration-inequalities/markov-s-inequality/ae-lt-top.md)
- [Distribution function of an exponential random variable](../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/measure-real-le-of-has-law-exp-measure.md)
- [Independent exponential holding times of Kingman's $n$-coalescent](../partition-valued-kingman-coalescent/holding-times-and-jump-chain-of-kingman-s-n-coal.md)
- [Law of a sum of independent exponential variables with distinct rates](../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/has-law-sum-hypoexp-measure.md)
- [Continuity of probability measures from above](../../../MeasureTheory/measures/measures-and-countable-additivity/continuity-of-measures/measure-continuity.md)
- [Kingman's coalescent comes down from infinity](../partition-valued-kingman-coalescent/kingman-s-coalescent-comes-down-from-infinity.md): the infinite-genealogy identification in law, separate from the auxiliary partial-sum coupling.

## Expansion

1. Almost sure finiteness of the sum of the independent holding times and convergence of
   $T_{\mathrm{MRCA},n}$ to $T_\infty$ in $L^2$, with convergence of the first two moments.
2. Let $M_n$ be the first time that labels $1,\dots,n$ lie in one block of Kingman's coalescent on
   $\mathbb N$, and $M$ the first time only one block remains. Then $M_n \uparrow M$ almost surely,
   and $M_n$ has the law of $T_{\mathrm{MRCA},n}$ for each $n \ge 2$. The equality in law concerns
   the individual times and their limits, not the joint laws of the two sequences.

## Sources

- S. Tavaré, "Line-of-descent and genealogical processes, and their applications in population genetics models", Theoretical Population Biology 26 (1984), 119–164, <https://doi.org/10.1016/0040-5809(84)90027-3>, Section 6 (as $i \to \infty$ the expected time to a single ancestor is $2$ and the variance is $4\pi^2/3 - 12 \approx 1.16$, attributed there to Watterson (1982)).
