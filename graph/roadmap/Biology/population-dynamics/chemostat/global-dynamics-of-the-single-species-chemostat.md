# Global dynamics of the single-species chemostat

For the chemostat with dilution rate $D > 0$, feed concentration $S_f > 0$, yield $y > 0$ and an increasing $C^1$ growth rate $\mu$ with $\mu(0) = 0$ (for example the Monod rate $\mu(S) = \mu_m S/(K_s + S)$), $\dot S = D(S_f - S) - y^{-1}\mu(S) X$ and $\dot X = (\mu(S) - D) X$, let the break-even concentration $\lambda$ be the solution of $\mu(\lambda) = D$, with $\lambda = \infty$ when there is none; for the Monod rate $\lambda = K_s D/(\mu_m - D)$ when $\mu_m > D$. Then for every initial condition with $S(0) \ge 0$ and $X(0) > 0$: (i) if $\lambda \ge S_f$, then $X(t) \to 0$ and $S(t) \to S_f$ (washout); (ii) if $\lambda < S_f$, then $(S(t), X(t)) \to (\lambda, y(S_f - \lambda))$. This is the case of one species of the competitive exclusion principle in the form of Rapaport and Veruete (Proposition 1 and Lemma 1, stated with unit yield, which the rescaling $x = X/y$ achieves); the proof uses the conserved relaxation $\frac{d}{dt}(S + X/y) = D(S_f - S - X/y)$.

## Depends on

- [Chemostat equilibria and the washout threshold](chemostat-equilibria-and-washout.md)
- [Single-species chemostat with unit yield](single-species-chemostat-with-unit-yield.md)
- [Single-species chemostat break-even concentration](single-species-chemostat-break-even-concentration.md)

## Proof depends on

- [Chemostat: the total substrate equivalent relaxes to the feed](chemostat-total-substrate-reduction.md)
- [Washout of the single-species chemostat](washout-of-the-single-species-chemostat.md)
- [Convergence to the positive equilibrium of the single-species chemostat](convergence-of-the-single-species-chemostat.md)
- Yield rescaling $x = X / y$ (converting general yield $y > 0$ and feed $S_f$ to unit yield $y = 1$ with $S_{\rm in} = S_f$).

## Expansion

1. The equilibria and the washout threshold: $\lambda < S_f$ exactly when $D < \mu(S_f)$, the critical dilution rate.
2. The yield rescaling step $x = X / y$ reducing the general-yield system to the [unit-yield washout](washout-of-the-single-species-chemostat.md) and [unit-yield convergence](convergence-of-the-single-species-chemostat.md) results, together with general-$\mu$ global forward existence.
3. For $D > \mu(S_f)$, washout is strengthened by the [exponential attraction to chemostat washout above the critical dilution rate](exponential-attraction-to-chemostat-washout.md); the boundary case $\lambda = S_f$ ($D = \mu(S_f)$) gives convergence to washout without an exponential rate.
4. For the Monod rate, part (ii) specializes to [global convergence of the chemostat](global-convergence-of-the-chemostat.md) and part (i) with $\lambda > S_f$ is the global counterpart of the local [unconditional exponential stability of washout](unconditional-exponential-stability-of-chemostat-washout.md), without a rate.

## Related results

- [Global convergence of the chemostat](global-convergence-of-the-chemostat.md)
- [Competitive exclusion in the chemostat](competitive-exclusion-in-the-chemostat.md)

## Sources

- A. Rapaport and M. Veruete, A new proof of the competitive exclusion principle in the chemostat, Discrete Contin. Dyn. Syst. Ser. B 24 (2019), 3755–3764, Section 2, Definition 1, Proposition 1, Lemma 1. <https://doi.org/10.3934/dcdsb.2018314>
- Original result: S. B. Hsu, S. Hubbell and P. Waltman, A mathematical theory for single-nutrient competition in continuous cultures of micro-organisms, SIAM J. Appl. Math. 32 (1977), 366–383. <https://doi.org/10.1137/0132030> The global statements for Monod growth follow Rapaport and Veruete (2019), who attribute the first proof to this paper.
