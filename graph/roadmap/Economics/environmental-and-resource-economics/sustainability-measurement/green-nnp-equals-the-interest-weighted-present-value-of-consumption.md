# Green NNP equals the interest-weighted present value of consumption

Work in the economy of [one-sided unsustainability tests from net investment and green NNP](one-sided-unsustainability-tests.md), with real consumption prices $P$, optimal consumption $C^\ast$, green net national product $Y = P\cdot C^\ast + Q\cdot I^\ast$ and real interest rate $R$. By the relation $\dot Y = R\,Q\cdot I^\ast$ stated there (Asheim and Weitzman's Proposition 3), $\dot Y = R\,(Y - P\cdot C^\ast)$.

**Theorem.** Fix $t$. Suppose that on $[t, \infty)$ the interest rate is a constant $R > 0$, $Y$ is differentiable with $\dot Y = R\,(Y - P\cdot C^\ast)$, and $s \mapsto P(s)\cdot C^\ast(s)$ is continuous. Then:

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

**Proof.** *Part 1.* The function $s \mapsto -Y(s)e^{-R(s - t)}$ is continuous on $[t, S]$ and has derivative

$$
(RY(s) - \dot Y(s))e^{-R(s - t)} = R\,P(s)\cdot C^\ast(s)\, e^{-R(s - t)},
$$

which is continuous. The [integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md) gives part 1.

*Part 2.* By part 1, $R\int_t^S P\cdot C^\ast e^{-R(s-t)}\, ds$ converges to $Y(t)$ when $Y(S)e^{-R(S - t)} \to 0$. The middle expression equals $Y(t)/R$ because $\int_t^S e^{-R(s - t)}\, ds = (1 - e^{-R(S - t)})/R \to 1/R$.

This is the source's Proposition 2, the multiple-goods form of Weitzman's present-value equivalence of NNP. Its proof integrates this relation; part 2 states the boundary condition under which the integral equals $Y(t)/R$. The source calls the last integral wealth. In the augmented, non-autonomous economy, the same holds with augmented green NNP in place of $Y$.

## Expansion

Statement prerequisites:

- [One-sided unsustainability tests from net investment and green NNP](one-sided-unsustainability-tests.md)

Proof prerequisites:

- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Sources

- J. C. V. Pezzey, "One-sided sustainability tests with amenities, and changes in technology, trade and population", *Journal of Environmental Economics and Management* 48(1):613–631, 2004, <https://doi.org/10.1016/j.jeem.2003.10.002>; version of record: Section 2.3, Proposition 2 (equations (15)–(16)) and its proof, printed pp. 618–619.
