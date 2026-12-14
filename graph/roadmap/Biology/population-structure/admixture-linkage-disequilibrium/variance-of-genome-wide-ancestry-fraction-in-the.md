# Variance of a single-chromosome ancestry fraction

In the stationary [Poisson-relabeling model](poisson-switch-markov-model-of-local-ancestry-al.md),
let $T>0$, $0\le\alpha\le1$ and $L>0$ Morgans. The chromosome ancestry
fraction $X=L^{-1}\int_0^L I_x\thinspacedx$ has

$$\mathbb E X=\alpha,\qquad
 \operatorname{Var}X=\alpha(1-\alpha)
 \frac{2(TL-1+e^{-TL})}{(TL)^2}.$$

The normalized factor tends to $1$ as $TL\to0$ and is asymptotic to
$2/(TL)$ as $TL\to\infty$. For $\alpha=0$ or $1$ the variance is zero
identically. This is a single-chromosome, fixed-ancestry-proportion
idealization, not total variance across pedigrees or genomes.

## Depends on

- [Stationary Poisson-relabeling model of local ancestry](poisson-switch-markov-model-of-local-ancestry-al.md)

## Proof depends on

- [Variance of an ancestry fraction as a double covariance integral](variance-of-ancestry-fraction-as-double-covariance-integral.md)
- [Evaluation and asymptotics of the exponential covariance integral](exponential-covariance-integral-evaluation-and-asymptotics.md)

## Expansion

Prove the double-integral covariance representation in [Variance of an ancestry fraction as a double covariance integral](variance-of-ancestry-fraction-as-double-covariance-integral.md). Establish the closed-form evaluation, the bounds in $(0,1)$, and the small- and large-exposure limits in [Evaluation and asymptotics of the exponential covariance integral](exponential-covariance-integral-evaluation-and-asymptotics.md). Distinguish genealogical variance, assortment variance, drift effects and correlations between chromosomes from this fixed-$\alpha$ variance. Distinguish the exposure convention from a calendar-generation count.

## Sources

- S. Gravel, *Population genetics models of local ancestry* (2012), <https://doi.org/10.1534/genetics.112.139808>, <https://arxiv.org/abs/1202.4811>, assortment-variance discussion and equation (8), pp. 15–16. The exact covariance integral above belongs to the specified Poisson-relabeling model, not to all terms of equation (8).
