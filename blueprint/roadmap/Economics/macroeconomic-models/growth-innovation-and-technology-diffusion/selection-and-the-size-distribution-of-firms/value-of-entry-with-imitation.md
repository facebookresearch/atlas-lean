# Value of entry with imitation

In the [technology adoption economy with firm selection](technology-adoption-economy-with-firm-selection.md), let $r > \kappa$, $\xi > 0$, $\delta > 0$ and $\zeta > 1$, let the value of a firm of size $s$
be the source's equation (11),

$$V(s) = \frac{1}{r - \kappa}\cdot\frac{\xi}{1 + \xi}\Bigl(e^{s-b} - 1 - \frac{1 - e^{-\xi(s-b)}}{\xi}\Bigr)\quad(s \ge b),$$

and let entrants draw sizes from the density $f(x + \delta)$, $x > b - \delta$, with $f(s) = \zeta^2(s - b)e^{-\zeta(s-b)}$ the [stationary size distribution with imitation](stationary-size-distribution-with-imitation.md).
Then the zero-profit condition $\lambda_E = \lambda_F\int_b^\infty V(x)f(x + \delta)\,dx$, the source's (26), reads as its (30):

$$\frac{\lambda_E}{\lambda_F} = \frac{\xi e^{-\zeta\delta}}{r - \kappa}\cdot\frac{(\zeta - 1)\zeta(\zeta + \xi)\delta + \zeta(\zeta + \xi) + (\zeta - 1)(\zeta + \xi) + (\zeta - 1)\zeta}{(\zeta - 1)^2(\zeta + \xi)^2} .$$

The right-hand side is strictly increasing in $\xi$ and strictly decreasing in $r - \kappa$ and in $\zeta$, each with the other two held fixed.

*Proof.*

- *The integral.* With $u = x - b$ and, for $c > -\zeta$,

    $$I(c) = \int_0^\infty e^{-cu}\zeta^2(u + \delta)e^{-\zeta(u+\delta)}du = \zeta^2e^{-\zeta\delta}\Bigl[\frac{1}{(\zeta + c)^2} + \frac{\delta}{\zeta + c}\Bigr],$$

    the integral equals, finite since $\zeta > 1$,

    $$\frac{\xi}{(1 + \xi)(r - \kappa)}\Bigl[I(-1) - \Bigl(1 + \frac1\xi\Bigr)I(0) + \frac{I(\xi)}{\xi}\Bigr] .$$

    The terms in $\delta$ combine by the identity

    $$\frac{1}{\zeta - 1} - \frac1\zeta - \frac{1}{\xi\zeta} + \frac{1}{\xi(\zeta + \xi)} = \frac{1 + \xi}{\zeta(\zeta - 1)(\zeta + \xi)},$$

    and the remaining terms by the identity

    $$\frac{\zeta^2}{(\zeta - 1)^2} - \frac{1 + \xi}{\xi} + \frac{\zeta^2}{\xi(\zeta + \xi)^2} = \frac{(1 + \xi)N_0}{(\zeta - 1)^2(\zeta + \xi)^2},$$

    where $N_0$ is the numerator of (30) without its $\delta$ term; it follows by multiplying out. Together the identities give (30).

- *Monotonicity.* Write the fraction in (30) as

    $$\frac{a}{(\zeta - 1)^2(\zeta + \xi)} + \frac{\zeta}{(\zeta - 1)(\zeta + \xi)^2},\qquad a = (\zeta - 1)\zeta\delta + 2\zeta - 1 > 0 .$$

    - *In $r - \kappa$.* It enters only through the positive factor $1/(r - \kappa)$.
    - *In $\xi$.* With $a$ as above, the $\xi$-dependent part is $\xi a/(\zeta + \xi) + \xi(\zeta - 1)\zeta/(\zeta + \xi)^2$, whose derivative is

        $$\frac{\zeta[a(\zeta + \xi) + (\zeta - 1)(\zeta - \xi)]}{(\zeta + \xi)^3},$$

        and the bracket equals $a\zeta + (\zeta - 1)\zeta + \xi[(\zeta - 1)\zeta\delta + \zeta] > 0$.

    - *In $\zeta$.* The first summand is

        $$\frac{\delta\zeta}{(\zeta - 1)(\zeta + \xi)} + \frac{2\zeta - 1}{(\zeta - 1)^2(\zeta + \xi)} .$$

        Each of $\zeta/(\zeta - 1)$, $(2\zeta - 1)/(\zeta - 1)^2$,
        $1/(\zeta + \xi)$ and $e^{-\zeta\delta}$ is positive and strictly decreasing on $\zeta > 1$, so every term, and hence the right-hand side, is strictly decreasing. $\square$

The source writes the zero-profit condition as (30) in its Appendix I and asserts these monotonicity properties in the existence part of the proof of
its Proposition 2; the computations here are this page's own. The value function (11) is taken from the source. The existence argument and
Proposition 2 are not stated here.

## Depends on

- [Technology adoption economy with firm selection](technology-adoption-economy-with-firm-selection.md)
- [Stationary size distribution with imitation](stationary-size-distribution-with-imitation.md)

## Proof depends on

None.

## Sources

- E. G. J. Luttmer, "Selection, growth, and the size distribution of firms", *Quarterly Journal of Economics* 122(3):1103–1144, 2007, <https://doi.org/10.1162/qjec.122.3.1103>, equations (11), (25) and (26) (printed pp.1115, 1125 and 1126), and Appendix I, equation (30) and the paragraph after it (printed p.1140).
