# Variance of a single-chromosome ancestry fraction

In the stationary [Poisson-relabeling model](poisson-switch-markov-model-of-local-ancestry-al.md),
let $T>0$, $0\le\alpha\le1$ and $L>0$ Morgans. The chromosome ancestry
fraction $X=L^{-1}\int_0^L I_x\,dx$ has

$$\mathbb E X=\alpha,\qquad
 \operatorname{Var}X=\alpha(1-\alpha)
 \frac{2(TL-1+e^{-TL})}{(TL)^2}.$$

The normalized factor tends to $1$ as $TL\to0$ and is asymptotic to
$2/(TL)$ as $TL\to\infty$. For $\alpha=0$ or $1$ the variance is zero
identically. This is a single-chromosome, fixed-ancestry-proportion
idealization, not total variance across pedigrees or genomes.

## Depends on

- [Stationary ancestry model and its covariance](poisson-switch-markov-model-of-local-ancestry-al.md)

## Proof depends on

- [Variance of an ancestry fraction as a double covariance integral](variance-of-ancestry-fraction-as-double-covariance-integral.md)
- [Evaluation and asymptotics of the exponential covariance integral](exponential-covariance-integral-evaluation-and-asymptotics.md)
- [Taylor remainder of the real exponential at zero](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/exponential-taylor-remainder-at-zero.md)

## Remarks

The source's claims beyond the statement above.

Gravel distinguishes genealogical variance, assortment variance and
drift effects. Those additional sources of variation and correlations
between chromosomes are not represented by this fixed-$\alpha$ process.
The exposure convention in the model is not silently identified with a
calendar-generation count.

## Sources

- Mathlib, `Real.exp_sub_sum_range_succ_isLittleO_pow` with $n=2$ (second-order remainder for the limit as $TL\to0$).
- S. Gravel, *Population genetics models of local ancestry* (2012), <https://doi.org/10.1534/genetics.112.139808>, <https://arxiv.org/abs/1202.4811>, assortment-variance discussion and equation (8), pp. 15–16. The exact covariance integral above belongs to the specified Poisson-relabeling model, not to all terms of equation (8).
