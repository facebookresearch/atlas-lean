# Central limit theorem for geometrically ergodic reversible Markov chains

Let $(X_n)_{n\ge0}$ be a discrete-time Markov chain with transition kernel $P$ on a countably generated measurable state space $(S,\mathcal S)$ and stationary probability $\pi$. Assume that $P$ is $\varphi$-irreducible and aperiodic in the general-state-space sense, $\pi$-reversible (so $\pi(dx)P(x,dy)$ is symmetric), and [geometrically ergodic in total variation](geometric-ergodicity-in-total-variation.md): one rate $0<\rho<1$ and finite state-dependent bounds $M_x$ give $d_{\mathrm{TV}}(P^n(x,\cdot),\pi)\le M_x\rho^n$ for all $n\ge1$, for $\pi$-almost every $x$.

For measurable $h:S\to\mathbb R$ with $\pi(h^2)<\infty$, set $f=h-\pi(h)$ and $S_n=\sum_{i=1}^n f(X_i)$. If $X_0\sim\pi$, then for some finite $\sigma^2\ge0$,

$$\frac{S_n}{\sqrt n}\ \xrightarrow{\,d\,}\ N(0,\sigma^2),\qquad \sigma^2=\lim_{n\to\infty}\frac1n\mathbb E_\pi[S_n^2].$$

The law $N(0,0)$ is the point mass at zero. For $\pi$-almost every fixed $x$, the chain started at $X_0=x$ has the **same weak limit** with the same centering and $\sigma^2$. The second-moment formula is for stationary start only: the transfer asserts neither convergence from every $x$ nor convergence of nonstationary second moments.

## Depends on

- [Markov chain with respect to a filtration](../markov-chains/chapman-kolmogorov-equations/is-markov-chain.md)
- [Geometric ergodicity in total variation](geometric-ergodicity-in-total-variation.md)
- [Total variation distance between finite measures](../convergence-of-measures/total-variation-distance/total-variation-dist.md)
- [Detailed balance makes the joint law symmetric](../bayesian-statistics/function-space-mcmc/map-swap-comp-prod-eq-of-is-reversible.md), for $\pi$-reversibility.
- [Convergence in distribution through bounded continuous functions](../convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/weak-convergence-bounded-continuous.md)

## Proof depends on

- [Geometric ergodicity gives absolute L² contraction for reversible chains](absolute-l2-contraction-for-reversible-chains.md)
- [Martingale central limit theorem, Lindeberg form](martingale-clt-under-the-conditional-variance-no/tendsto-in-distribution-martingale-cond-2.md), usable for the normalized stationary square-integrable martingale differences, which need not be bounded.

## Proof route

With $X_0\sim\pi$, the absolute norm bound gives $\|P^k f\|_2\le\beta^k\|f\|_2$ for $\beta<1$. The series $g=\sum_{k\ge0}P^k f$ converges in $L^2(\pi)$ and solves $g-Pg=f$ there. Writing $D_i=g(X_i)-Pg(X_{i-1})$, the Markov property gives martingale differences and

$$S_n=\sum_{i=1}^n D_i+Pg(X_0)-Pg(X_n).$$

The boundary term divided by $\sqrt n$ vanishes in $L^2$ by stationarity. The source uses the stationary ergodic martingale CLT (Theorem 31); in the Lindeberg formulation, the conditional variances are an ergodic average and stationarity reduces the Lindeberg bound to the square-integrable tail of $D_1$. Orthogonality gives $n^{-1}\mathbb E_\pi[(\sum_{i=1}^n D_i)^2]=\mathbb E_\pi[D_1^2]$; the $L^2$-small boundary term yields the stationary variance formula, also when that variance is zero.

For the fixed-start transfer (Proposition 29), take $x$ with $d_{\mathrm{TV}}(P^m(x,\cdot),\pi)\to0$. At a sufficiently large fixed $m$, couple the two time-$m$ laws with disagreement probability as small as desired and use the same future on agreement. Equivalently, the laws of the two future blocks differ by at most this time-$m$ distance, since both use the same transition kernel. Removing the fixed initial terms of $S_n$ changes the normalized sum by a quantity tending to zero in probability for either start. This compares weak limits, not moments.

## Expansion

The stationary proof needs the $L^2$ kernel action and Poisson-series solution on equivalence classes, ergodicity of the stationary path law, and the square-integrable martingale decomposition. The fixed-start part needs the tail-law comparison by total variation and a finite-prefix negligibility step. The [finite-chain CLT](central-limit-theorem-for-finite-markov-chains.md) is a separate finite-state theorem, not a proof of these general-state-space steps.

## Remarks

At stationarity, if $\operatorname{Var}_\pi(h)>0$, $\sigma^2=\tau\operatorname{Var}_\pi(h)$, where $\tau=1+2\sum_{k\ge1}\operatorname{Corr}_\pi(h(X_0),h(X_k))$ is the integrated autocorrelation time (the two-sided sum with negative lags counted by stationarity). The correlation series is absolutely summable here by the absolute $L^2$ bound. If $\operatorname{Var}_\pi(h)=0$, the variance is zero and the correlation formula is not needed. For Metropolis–Hastings and random-scan Gibbs samplers **satisfying the hypotheses**, $\hat\sigma/\sqrt n$ estimates the Monte Carlo standard error of the average when $\hat\sigma$ consistently estimates $\sigma$.

Uniformly ergodic chains need only $\pi(h^2)<\infty$ (Theorem 23). Geometric ergodicity without reversibility suffices with $\pi(|h|^{2+\delta})<\infty$ for some $\delta>0$ (Theorem 24); it need not suffice with only a second moment, by Häggström's counterexample (Theorem 26). The deterministic-scan Gibbs sampler is generally not reversible, so another argument is needed, for instance Theorem 24 when its assumptions hold. These are distinct results; this page states only the scalar reversible-chain limit.

## Sources

- G. O. Roberts and J. S. Rosenthal, [*General state space Markov chains and MCMC algorithms*](https://www2.stat.duke.edu/~scs/Courses/Stat376/Papers/RobeRose2004.pdf), *Probability Surveys* 1 (2004), 20–71, doi:10.1214/154957804100000024. §2 (samplers); §§3.2–3.4 (chain assumptions); §5, eq. (19) (stationary asymptotic variance); Theorems 23–26 and Proposition 29, pp. 53–55; §5.3, pp. 55–57 (Theorem 31, Theorem 32, Corollary 33 and the Poisson-equation proof of Theorem 25).
- G. O. Roberts and J. S. Rosenthal, [*Geometric ergodicity and hybrid Markov chains*](https://www.maths.tcd.ie/EMIS/journals/EJP-ECP/article/download/981/981-3327-1-PB.pdf), *Electronic Communications in Probability* 2 (1997), 13–25. Displayed Corollary 2.1, p. 20, last sentence (scalar limit at $t=1$; cited as “Corollary 3” in the 2004 survey).
