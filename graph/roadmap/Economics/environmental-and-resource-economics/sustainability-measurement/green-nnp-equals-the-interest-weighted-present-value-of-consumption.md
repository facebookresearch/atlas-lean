# Green NNP equals the interest-weighted present value of consumption

Work in the economy of [one-sided unsustainability tests from net investment and green NNP](one-sided-unsustainability-tests.md), with real consumption prices $P$, optimal consumption $C^\ast$, green net national product $Y = P\cdot C^\ast + Q\cdot I^\ast$ and real interest rate $R$.

**Theorem.** Fix $t$. Suppose that on $[t, \infty)$ the interest rate is a constant $R > 0$, $Y$ is differentiable within $[t, \infty)$ (one-sided at $t$) with $\dot Y = R\,(Y - P\cdot C^\ast)$, and $s \mapsto P(s)\cdot C^\ast(s)$ is continuous. Then:

1. for every $S \ge t$,

    $$
    Y(t) - Y(S)e^{-R(S - t)} = R\int_t^S P(s)\cdot C^\ast(s)\, e^{-R(s - t)}\, ds;
    $$

2. the limit

    $$
    \int_t^\infty P\cdot C^\ast e^{-R(s-t)}\, ds = \lim_{S\to\infty}\int_t^S P(s)\cdot C^\ast(s)e^{-R(s-t)}\, ds
    $$

    exists and equals $Y(t)/R$ if $Y(S)e^{-R(S - t)} \to 0$ as $S \to \infty$. In that case

    $$
    Y(t) = R\int_t^\infty P(s)\cdot C^\ast(s)\, e^{-R(s - t)}\, ds, \qquad \frac{Y(t)}{R} = \int_t^\infty Y(t)\, e^{-R(s - t)}\, ds = \int_t^\infty P(s)\cdot C^\ast(s)\, e^{-R(s - t)}\, ds.
    $$

## Expansion

Statement prerequisites:

- [One-sided unsustainability tests from net investment and green NNP](one-sided-unsustainability-tests.md)

Proof prerequisites:

- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Sources

- J. C. V. Pezzey, "One-sided sustainability tests with amenities, and changes in technology, trade and population", *Journal of Environmental Economics and Management* 48(1):613–631, 2004, <https://doi.org/10.1016/j.jeem.2003.10.002>; version of record: Section 2.3, Proposition 2 (equations (15)–(16)) and its proof, printed pp. 618–619.
