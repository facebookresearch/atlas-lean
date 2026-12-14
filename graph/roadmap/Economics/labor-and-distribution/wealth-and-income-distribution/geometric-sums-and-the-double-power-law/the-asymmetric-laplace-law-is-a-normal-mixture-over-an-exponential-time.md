
# The asymmetric Laplace law is a normal mixture over an exponential time

Consider the [Laplace distribution](asymmetric-laplace-and-double-pareto-distributions.md) with mode $0$ and rates $\alpha, \beta > 0$, and let $a = 1/\alpha - 1/\beta$ and $\sigma^2 = 2/(\alpha \beta)$. Then:

1. its characteristic function is

    $$\varphi(t) = \frac{1}{1 - i a t + \sigma^2 t^2/2} \qquad (t \in \mathbb R);$$

2. its mean is $a$ and its variance is $1/\alpha^2 + 1/\beta^2 = a^2 + \sigma^2$;
3. if $W$ is standard exponential and $Z$ is standard normal, independent of $W$, then $\sqrt W\, \sigma Z + a W$ has this distribution;
4. conversely, for every $a \in \mathbb R$ and $\sigma > 0$, the quadratic $\tfrac12 \sigma^2 \zeta^2 - a \zeta - 1 = 0$ has one negative root $-\alpha$ and one positive root $\beta$, and $\sqrt W \sigma Z + a W$ has the Laplace distribution with mode $0$ and these rates.

## Depends on

- [Asymmetric Laplace and double Pareto distributions](asymmetric-laplace-and-double-pareto-distributions.md)

## Proof depends on

- Mathlib (pinned), `MeasureTheory.Measure.ext_of_charFun` in `Mathlib/MeasureTheory/Measure/CharacteristicFunction/Basic.lean`: a finite measure on $\mathbb R$ is determined by its characteristic function.

*Item 1.* Let $c = \alpha\beta/(\alpha + \beta)$. Integrating each piece,

$$\varphi(t) = c \Bigl(\frac{1}{\beta + i t} + \frac{1}{\alpha - i t}\Bigr) = \frac{\alpha \beta}{(\beta + i t)(\alpha - i t)} = \frac{\alpha \beta}{\alpha \beta + i (\alpha - \beta) t + t^2}.$$

Dividing by $\alpha\beta$ and using $(\alpha - \beta)/(\alpha\beta) = -a$ and $1/(\alpha\beta) = \sigma^2/2$ gives the formula.

*Item 2.* $\int_0^\infty x e^{-\alpha x} dx = 1/\alpha^2$ and $\int_0^\infty x^2 e^{-\alpha x} dx = 2/\alpha^3$, so the mean is $c\,(1/\alpha^2 - 1/\beta^2) = 1/\alpha - 1/\beta$. The second moment is

$$2c\,(1/\alpha^3 + 1/\beta^3) = 2(\alpha^2 - \alpha\beta + \beta^2)/(\alpha^2\beta^2).$$

Subtracting the squared mean gives $1/\alpha^2 + 1/\beta^2$, which equals $a^2 + 2/(\alpha\beta) = a^2 + \sigma^2$.

*Item 3.* Conditioning on $W = w$, the characteristic function of $\sqrt w \sigma Z + a w$ is $e^{i a t w - \sigma^2 t^2 w/2}$. Integrating against $e^{-w}$, the integral converges because the real part of the exponent is $-(1 + \sigma^2 t^2/2) w$, and it equals $1/(1 - i a t + \sigma^2 t^2/2)$. By item 1 and the uniqueness of characteristic functions, the two laws coincide.

*Item 4.* The quadratic has discriminant $a^2 + 2\sigma^2 > 0$ and product of roots $-2/\sigma^2 < 0$, so its roots are $-\alpha < 0 < \beta$. Their sum $\beta - \alpha = 2a/\sigma^2$ and product $-\alpha\beta = -2/\sigma^2$ give $1/\alpha - 1/\beta = (\beta - \alpha)/(\alpha\beta) = a$ and $2/(\alpha\beta) = \sigma^2$, and item 3 applies.

## Sources
- A. A. Toda, "Incomplete market dynamics and cross-sectional distributions", *Journal of Economic Theory* 154:310–348, 2014, <https://doi.org/10.1016/j.jet.2014.09.015> (version read: the author's version deposited in an institutional repository, dated February 4, 2015; its numbering may differ from the journal article): Section 5.1, the characteristic function (5.3) and (5.4), the mean and variance, the quadratic (5.5), and the mixture representation used in the proof of Theorem 5.1 in the Appendix. The moment computations and the root analysis are written out on this page.
