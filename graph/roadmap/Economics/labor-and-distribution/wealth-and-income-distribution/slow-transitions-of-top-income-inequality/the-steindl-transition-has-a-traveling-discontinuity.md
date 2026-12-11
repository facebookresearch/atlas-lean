
# The Steindl transition has a traveling discontinuity

In the [Steindl model of random income growth](steindl-model-of-random-income-growth.md) with growth rate $\mu$, reset rate $\delta$ and $\zeta = \delta/\mu$, start from the stationary density of an earlier economy, $p_0(x) = \zeta_0 e^{-\zeta_0 x}$ with $\zeta_0 > 0$. Then:

1. the transition is

    $$p(x, t) = \begin{cases} \zeta e^{-\zeta x}, & 0 \le x < \mu t, \\ \zeta_0\, e^{-\zeta_0 x + (\zeta_0 - \zeta)\mu t}, & x > \mu t, \end{cases}$$

2. for every $x > 0$, $p(x, t) = p_\infty(x)$ for all $t > x/\mu$, while $-\partial_x \log p(x, t) = \zeta_0$ for $x > \mu t$. So the local exponent at $x$ keeps its old value $\zeta_0$ until time $x/\mu$ and then jumps to $\zeta$, and the exponent of the far tail never changes in finite time.

## Depends on

- [Steindl model of random income growth](steindl-model-of-random-income-growth.md)

## Sources
- X. Gabaix, J.-M. Lasry, P.-L. Lions and B. Moll, "The dynamics of inequality", *Econometrica* 84(6):2071–2111, 2016, <https://doi.org/10.3982/ECTA13569> (version read: the typeset journal article): Section 4.2.3, Lemma 1 with the formula (23), and the discussion after it of the traveling discontinuity and the slow convergence of the tail exponent. The source states the lemma.
