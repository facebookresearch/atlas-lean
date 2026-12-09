# Steady states, hysteresis and the static lake game

Consider the [shallow lake model](shallow-lake-model.md) with constant loading $a$.

**Theorem.**

1. The steady states are the solutions $x \ge 0$ of $a = \phi(x)$, where $\phi(x) = bx - \frac{x^2}{x^2 + 1}$.
2. If $b \ge 3\sqrt3/8$, then $\phi$ is nondecreasing on $[0, \infty)$, and every loading $a \ge 0$ has exactly one steady state.
3. If $b < 3\sqrt3/8$, then $\phi$ has a local maximum followed by a local minimum on $(0, \infty)$, and for loadings strictly between the larger of $0$ and the local minimum value and the local maximum value there are three steady states. The outer two are stable and the middle one is unstable. If moreover $b \le 1/2$, the local minimum value is $\le 0$, so once the lake has reached a steady state beyond the local minimum, no nonnegative loading brings the stock back below the local maximum point: even with zero loading it settles at the positive root of $\phi$ beyond the local minimum.
4. *(Static management.)* If the $n$ communities choose constant loadings to maximize $\sum_i (\ln a_i - c x^2)$ subject to the steady-state condition, an interior optimum satisfies

    $$
    b - \frac{2x}{(x^2 + 1)^2} - 2cx\Big(bx - \frac{x^2}{x^2 + 1}\Big) = 0.
    $$

    If instead each community maximizes $\ln a_i - c x^2$ given the others' loadings, an interior Nash equilibrium satisfies

    $$
    b - \frac{2x}{(x^2 + 1)^2} - \frac{2c}{n}\, x\Big(bx - \frac{x^2}{x^2 + 1}\Big) = 0.
    $$

*Proof sketch.* $\phi'(x) = b - 2x/(x^2 + 1)^2$. The function $2x/(x^2 + 1)^2$ attains its maximum $3\sqrt3/8$ at $x = 1/\sqrt3$, which gives parts 2 and 3; the local minimum value is $\le 0$ exactly when $b \le x/(1 + x^2)$ for some $x > 0$, that is, when $b \le 1/2$. A steady state is stable exactly when $\phi$ is increasing there. In the static problems, substituting $a_i = a/n$ and $a = \phi(x)$ reduces each problem to one variable, and the stated equations are the first-order conditions.

The flip makes management path-dependent: after a flip to the eutrophic state, loading must be cut below the level at which the flip occurred before the lake returns.

## Depends on

- [The shallow lake model](shallow-lake-model.md)

## Proof depends on

None.

## Sources

- K.-G. Mäler, A. Xepapadeas and A. de Zeeuw, "The economics of shallow lakes", *Environmental and Resource Economics* 26(4):603–624, 2003, <https://doi.org/10.1023/B:EARE.0000007351.99227.42>; published version (repository scan of the journal article), read from page images: Section 2 (the steady-state curve and the cases $b \ge 3\sqrt3/8$, $1/2 < b < 3\sqrt3/8$ and $b \le 1/2$, figures 1–3) and Section 3 (equations (3)–(6)).
