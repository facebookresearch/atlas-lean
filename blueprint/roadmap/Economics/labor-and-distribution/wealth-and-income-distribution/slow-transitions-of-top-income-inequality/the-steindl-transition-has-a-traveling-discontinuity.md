
# The Steindl transition has a traveling discontinuity

In the [Steindl model of random income growth](steindl-model-of-random-income-growth.md) with growth rate $\mu$, reset rate $\delta$ and $\zeta = \delta/\mu$, start from the stationary density of an earlier economy, $p_0(x) = \zeta_0 e^{-\zeta_0 x}$ with $\zeta_0 > 0$. Then:

1. off the line $x = \mu t$, every transition equals

    $$p(x, t) = \begin{cases} \zeta e^{-\zeta x}, & 0 \le x < \mu t, \\ \zeta_0\, e^{-\zeta_0 x + (\zeta_0 - \zeta)\mu t}, & x > \mu t, \end{cases}$$

    and this function, with any values on the line $x = \mu t$ that decay at rate $\delta$ along it, is a transition;

2. $p(\cdot, t)$ is a probability density on $[0, \infty)$ for every $t \ge 0$, the line $x = \mu t$ being a single point for each $t$;
3. for every $x > 0$, $p(x, t) = p_\infty(x)$ for all $t > x/\mu$, while $-\partial_x \log p(x, t) = \zeta_0$ for $x > \mu t$. So the local exponent at $x$ keeps its old value $\zeta_0$ until time $x/\mu$ and then jumps to $\zeta$, and the exponent of the far tail never changes in finite time.

## Depends on

- [Steindl model of random income growth](steindl-model-of-random-income-growth.md)

## Proof depends on

The proof follows the characteristics of the transport condition; it cites no outside theorem.

*Part 1.* Fix $(x, t)$ with $t > 0$. If $x > \mu t$, the characteristic through $(x, t)$ starts at $(x - \mu t, 0)$, so

$$p(x, t) = e^{-\delta t}\, p_0(x - \mu t) = \zeta_0\, e^{-\zeta_0 x + \zeta_0 \mu t - \delta t},$$

which is the second branch because $\delta = \zeta\mu$. If $0 \le x < \mu t$, the characteristic starts at $(0, t - x/\mu)$ with $t - x/\mu > 0$, so $p(x, t) = e^{-\delta x/\mu}\, \delta/\mu = \zeta e^{-\zeta x}$. These values are forced. The characteristic through a point of the line $x = \mu t$ stays on that line, so the conditions only require values there to decay at rate $\delta$ along it. Conversely, the function so defined satisfies the three conditions: the transport condition holds because each characteristic off the line stays in one region, $x - \mu t$ being constant along it, and both branches decay at rate $\delta$ along it.

*Part 2.* The first branch has mass $1 - e^{-\zeta \mu t} = 1 - e^{-\delta t}$, and the second

$$\int_{\mu t}^\infty \zeta_0\, e^{-\zeta_0 x + (\zeta_0 - \zeta)\mu t}\, dx = e^{-\zeta_0 \mu t + (\zeta_0 - \zeta)\mu t} = e^{-\delta t}.$$

*Part 3.* Read off the two branches.

## Sources
- X. Gabaix, J.-M. Lasry, P.-L. Lions and B. Moll, "The dynamics of inequality", *Econometrica* 84(6):2071–2111, 2016, <https://doi.org/10.3982/ECTA13569> (version read: the typeset journal article): Section 4.2.3, Lemma 1 with the formula (23), and the discussion after it of the traveling discontinuity and the slow convergence of the tail exponent. The source states the lemma; this page proves it by characteristics and adds that the transition is unique and stays a probability density.
