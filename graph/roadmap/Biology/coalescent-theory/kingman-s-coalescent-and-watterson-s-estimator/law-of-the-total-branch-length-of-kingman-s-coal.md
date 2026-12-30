# Law of the total branch length of Kingman's coalescent

Let $n \ge 2$ and let $(T_k)_{2 \le k \le n}$ be a
[family of Kingman holding times](kingman-times.md), independent with
$T_k \sim \mathrm{Exp}\binom k2$, and let
[$L_n = \sum_{k=2}^n k\, T_k$](total-length.md) be the total branch length. Then
$k\, T_k \sim \mathrm{Exp}((k - 1)/2)$ and

$$\mathbb P(L_n \le x) = \bigl(1 - e^{-x/2}\bigr)^{n-1}, \qquad x \ge 0 ;$$

that is, $L_n / 2$ has the law of the maximum of $n - 1$ independent $\mathrm{Exp}(1)$ variables. For $n = 2$
this is $L_2 \sim \mathrm{Exp}(1/2)$, and the mean is $2 \sum_{j=1}^{n-1} 1/j$, as
[computed directly](integral-total-length.md).

## Depends on

- [Kingman holding times](kingman-times.md)
- [Total branch length](total-length.md)
- [Exponential law with positive rate](../../../Probability/stochastic-processes/coalescence-and-consensus-limit-laws/exponential-law.md)
- [Independent random variables](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [Positivity of the number of pairs](choose-two-pos.md)
- [Scaling a gamma random variable](../../../Probability/distributions/continuous/gamma-and-chi-square-laws/gamma-distribution/gamma-scaling/gamma-measure-map-const-mul.md)
- [Measurable functions of independent random variables are independent](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-comp.md)
- [Sums of independent exponential variables with distinct rates are hypoexponential](../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/has-law-sum-hypoexp-measure.md)
- [Integrals against the hypoexponential law](../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/integral-hypoexp-measure-eq.md)
- [Laplace transform of the total branch length](../site-frequency-spectrum/infinite-sites-sampling-formula/integral-exp-neg-mul-total-length.md)
- [Distribution function of an exponential random variable](../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/measure-real-le-of-has-law-exp-measure.md)
- [Distribution function of a maximum of independent random variables](../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/measure-real-i-sup-le.md)
- [Expected total branch length of the coalescent](integral-total-length.md)

## Sources

- S. Tavaré, "Line-of-descent and genealogical processes, and their applications in population genetics models", Theoretical Population Biology 26 (1984), 119–164, <https://doi.org/10.1016/0040-5809(84)90027-3>, Section 9.1, the integral form of equation (9.5), $\mathbb P(K_i = n) = \int_0^\infty e^{-\theta x} \frac{(\theta x)^n}{n!} (i - 1) e^{-x} (1 - e^{-x})^{i-2}\, dx$, whose mixing density $(i - 1) e^{-x}(1 - e^{-x})^{i - 2}$ is the density of half the total branch length of a sample of size $i$.
