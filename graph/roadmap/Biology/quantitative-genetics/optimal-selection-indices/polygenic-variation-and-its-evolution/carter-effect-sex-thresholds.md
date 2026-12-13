# Carter effect in the two-threshold liability model

If one sex has a higher liability threshold, affected individuals of that sex carry more liability, so their relatives have a higher recurrence risk than relatives of affected individuals of the other sex.

Let liability be standard normal in both sexes, let thresholds satisfy $t_m<t_f$ so males are more often affected, and let the liability of a relative be bivariate normal with the liability of a male or a female proband with the same correlation $\rho\in(0,1)$.

**Theorem (Carter; Reich, James and Morris, 1972).** Under the hypotheses above, for any relative with fixed threshold $t$,

$$
\Pr(L_{\mathrm{rel}}>t\mid L_f>t_f)>\Pr(L_{\mathrm{rel}}>t\mid L_m>t_m).
$$

This follows because $\mathbb{E}[L\mid L>t]$ increases with $t$ and the conditional law of $L_{\mathrm{rel}}$ given the proband is stochastically increasing when $0<\rho<1$.

## Depends on

None.

## Proof depends on

- [Dempster–Lerner conversion from the observed to the liability scale](../../../statistical-genetics/ld-score-regression-and-summary-statistics/liability-scale-heritability-from-ld-score-regre/h2-eq-pop-liability-factor-mul.md)
- [Liability-scale R² of a jointly Gaussian score from its observed R²](../../../statistical-genetics/ld-score-regression-and-summary-statistics/liability-scale-heritability-from-ld-score-regre/corr-sq-liability-eq.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Sex-specific thresholds on a common liability scale.
2. Monotonicity of truncated-normal means in the threshold.
3. Ordering of recurrence risks via bivariate normal monotonicity.

## Sources

- [T. Reich, J. W. James and C. A. Morris, *The use of multiple thresholds in determining the mode of transmission of semi-continuous traits*, Annals of Human Genetics 36 (1972), 163-184](https://doi.org/10.1111/j.1469-1809.1972.tb00767.x)
