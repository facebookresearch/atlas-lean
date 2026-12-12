# Finite-Sample Bias of Exponential-Average Free-Energy Estimators

The exponential-average free-energy estimator overestimates the free-energy difference in expectation for every finite sample size, its bias decreases monotonically with the sample size, and the leading bias is an explicit variance ratio divided by the sample size.

Let $\beta>0$ and let $W_1,W_2,\dots$ be i.i.d. real random variables (work values or energy differences) with $\mathbb{E}|W_1| < \infty$ and $\mathbb{E}[e^{-\beta W_1}] < \infty$, and define $\Delta F$ by $e^{-\beta\Delta F}=\mathbb{E}[e^{-\beta W_1}]$. Put $Y_i=e^{-\beta W_i}$, $\mu=\mathbb{E}Y_1$, and

$$
\widehat{\Delta F}_N=-\beta^{-1}\log\Big(\frac1N\sum_{i=1}^Ne^{-\beta W_i}\Big),\qquad B_N=\mathbb{E}\,\widehat{\Delta F}_N-\Delta F .
$$

(a) $B_N$ is finite, $0\le B_{N+1}\le B_N\le\mathbb{E}W_1-\Delta F$ for all $N\ge1$, and $B_N>0$ for all $N$ unless $W_1$ is almost surely constant.

(b) If moreover $\mathbb{E}W_1^2 < \infty$ and $\mathbb{E}[e^{-2\beta W_1}] < \infty$, then

$$
\lim_{N\to\infty}N\,B_N=\frac{\operatorname{Var}(Y_1)}{2\beta\mu^2}.
$$

(c) If $W_1$ is Gaussian with variance $s^2>0$, then $\Delta F=\mathbb{E}W_1-\beta s^2/2$ and $\lim_{N\to\infty}NB_N=(e^{\beta^2s^2}-1)/(2\beta)$, so the sample size at which the bias falls below a fixed tolerance in the asymptotic regime grows exponentially in $\beta^2s^2$.

## Context

Exponential averaging underlies free-energy perturbation and the Jarzynski estimator; this result quantifies the systematic overestimate that persists at any finite sample size and explains why poorly overlapping states need exponentially many samples.

## Depends on

None.

## Proof depends on

None.

## Expansion

Jensen's inequality for the concave logarithm gives $\mathbb{E}\log\bar Y_N\le\log\mu$, and $\log\bar Y_N\ge N^{-1}\sum_i\log Y_i=-\beta\bar W_N$ gives finiteness and the upper bound $\mathbb{E}W_1-\Delta F$. Monotonicity follows by writing $\bar Y_{N+1}$ as the average of its $N+1$ leave-one-out means, each distributed as $\bar Y_N$, and applying concavity and exchangeability. For (b), expand $\log\bar Y_N$ to second order around $\mu$ on the event $\{\bar Y_N\ge\mu/2\}$, use uniform integrability of $N(\bar Y_N-\mu)^2$, and bound the complementary event, whose probability decays exponentially for nonnegative variables, with the second moment of $\bar W_N$. Part (c) is the Gaussian moment generating function. The prerequisites are Jensen's inequality, exchangeability arguments, the central limit theorem with uniform integrability, and a Chernoff bound for lower tails of nonnegative sums.

## Sources

- J. Gore, F. Ritort, C. Bustamante, Bias and error in estimates of equilibrium free-energy differences from nonequilibrium measurements, Proc. Natl. Acad. Sci. USA 100 (2003) 12564-12569. [doi:10.1073/pnas.1635159100](https://doi.org/10.1073/pnas.1635159100)
- D. M. Zuckerman, T. B. Woolf, Theory of a systematic computational error in free energy differences, Phys. Rev. Lett. 89 (2002) 180602. [doi:10.1103/PhysRevLett.89.180602](https://doi.org/10.1103/PhysRevLett.89.180602)
