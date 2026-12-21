# The value of time is the discounted stream of exogenous growth in green NNP

Work in the economy with time-dependent production possibilities of [one-sided tests when technology and prices change](one-sided-unsustainability-tests-when-technology-and-prices-change.md), with real interest rate $R$, value of time $Q_t$ and green NNP $Y$. Write $Y_t(s)$ for the derivative of green NNP with respect to time alone at $s$, that is, holding stocks and prices fixed (the source's $\partial Y(s)/\partial s$).

The source derives, from an envelope argument for augmented green NNP as a maximized value function (its (A.1)), the relation

$$
R\,Q_t - \dot Q_t = Y_t \qquad \text{(A.2)}.
$$

That envelope step is not proved here: (A.2) is a hypothesis.

**Theorem.** Fix $t$. Suppose that on $[t, \infty)$, $R$ and $Y_t$ are continuous, $Q_t$ is differentiable, and (A.2) holds. Put $D(s) = \exp\big(-\int_t^s R(s')\, ds'\big)$. Then:

1. for every $S \ge t$, $Q_t(t) - Q_t(S)D(S) = \int_t^S Y_t(s)D(s)\, ds$;
2. if $Q_t(S)D(S) \to 0$ as $S \to \infty$, then

    $$
    Q_t(t) = \int_t^\infty Y_t(s)\exp\Big(-\int_t^s R(s')\, ds'\Big)\, ds,
    $$

    the integral being the limit of $\int_t^S$. In particular, when $R$ is constant, $Q_t(t) = \int_t^\infty Y_t(s)e^{-R(s - t)}\, ds$.

**Proof.** By the [derivative of an interval integral at the upper endpoint](../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md), $\frac{d}{ds}\int_t^s R = R(s)$, because $R$ is continuous. With the derivative of the exponential (the restriction to $\mathbb{R}$ of [the complex exponential being its own derivative](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)) and the chain rule, $\dot D = -RD$. Hence

$$
\frac{d}{ds}\big[-Q_t(s)D(s)\big] = \big(R(s)Q_t(s) - \dot Q_t(s)\big)D(s) = Y_t(s)D(s),
$$

which is continuous. The [integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md), applied on $[t, S]$, gives part 1. Part 2 follows by letting $S \to \infty$. For constant $R$, $D(s) = e^{-R(s - t)}$.

This is the source's Proposition 5, equation (23), with the integration of (A.2) in its Appendix. The condition $Q_t(S)D(S) \to 0$ is the boundary condition for this integration. The value of time is forward-looking: it depends on the future exogenous growth of green NNP.

## Depends on

- [One-sided unsustainability tests when technology and prices change over time](one-sided-unsustainability-tests-when-technology-and-prices-change.md)

## Proof depends on

- [Derivative of an interval integral at the upper endpoint](../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- [The complex exponential is holomorphic and equal to its own derivative](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Sources

- J. C. V. Pezzey, "One-sided sustainability tests with amenities, and changes in technology, trade and population", *Journal of Environmental Economics and Management* 48(1):613–631, 2004, <https://doi.org/10.1016/j.jeem.2003.10.002>; version of record: Section 3, Proposition 5 (equation (23)), printed p. 621; Appendix, the proof of Proposition 5 ((A.1)–(A.2)), printed p. 629.
