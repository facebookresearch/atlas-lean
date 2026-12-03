# Augmented green NNP equals green NNP plus a time premium

Work in the economy with time-dependent production possibilities of [one-sided tests when technology and prices change](one-sided-unsustainability-tests-when-technology-and-prices-change.md), with constant real interest rate $R > 0$, green NNP $Y$, value of time $Q_t$, augmented green NNP $Y^\dagger = Y + Q_t$, and $Y_t$ the derivative of $Y$ with respect to time alone. Fix $t$, and suppose the following limits of $\int_t^S$ exist as $S \to \infty$:

$$
\Omega(t) = \int_t^\infty Y(s)e^{-R(s - t)}\, ds, \qquad \int_t^\infty \dot Y(s)e^{-R(s - t)}\, ds, \qquad \int_t^\infty Y_t(s)e^{-R(s - t)}\, ds.
$$

When $\Omega(t) \neq 0$, define the time-averaged growth rates

$$
G(t) = \frac{\int_t^\infty \dot Y(s)e^{-R(s - t)}\, ds}{\Omega(t)}, \qquad w(t) = \frac{\int_t^\infty Y_t(s)e^{-R(s - t)}\, ds}{\Omega(t)}.
$$

**Theorem.** Suppose $\Omega(t) \neq 0$, $Y(t) \neq 0$ and $R \neq G(t)$, and that:

- (i) $Y(t) = R\int_t^\infty P\cdot C^\ast e^{-R(s - t)}\, ds$ and $\dot Y = R(Y - P\cdot C^\ast)$ on $[t, \infty)$, as on [the PV-equivalence of green NNP](green-nnp-equals-the-interest-weighted-present-value-of-consumption.md);
- (ii) $Q_t(t) = \int_t^\infty Y_t(s)e^{-R(s - t)}\, ds$, as on [the value of time](the-value-of-time-is-the-discounted-stream-of-exogenous-growth-in-green-nnp.md).

Then:

1. $Y(t) = (R - G(t))\,\Omega(t)$ and $Q_t(t) = w(t)\,\Omega(t)$;
2. $Y^\dagger(t) = Y(t)\Big(1 + \dfrac{w(t)}{R - G(t)}\Big)$;
3. if $Q(t)\cdot I^\ast(t) \le -Y(t)\,w(t)/(R - G(t))$, then $Q(t)\cdot I^\ast(t) + Q_t(t) \le 0$, so under the hypotheses of the augmented-tests page the economy is unsustainable at $t$;
4. if part 2 holds on a neighbourhood of $t$ with $w$ and $G$ constant there, $w \ge 0$, $R > G$, $R > 0$ and $\dot Y(t) \le 0$, then $\dot Y^\dagger(t) \le 0$, so under the same hypotheses the economy is unsustainable at $t$.

**Proof.** *Part 1.* By (i), $R\,P\cdot C^\ast = RY - \dot Y$. So

$$
Y(t) = \int_t^\infty \big(RY(s) - \dot Y(s)\big)e^{-R(s - t)}\, ds = R\,\Omega(t) - G(t)\Omega(t),
$$

where the integral of the difference is the difference of the two convergent integrals. By (ii) and the definition of $w$, $Q_t(t) = w(t)\Omega(t)$.

*Part 2.* $Y^\dagger = Y + Q_t = Y + w\Omega$, and $\Omega = Y/(R - G)$ by part 1.

*Part 3.* By part 2, $Q_t(t) = Y(t)w(t)/(R - G(t))$, so the hypothesis gives $Q\cdot I^\ast + Q_t \le 0$ at $t$. Part 2 of the theorem on the augmented-tests page then gives $U^\ast(t) > U^m(t)$.

*Part 4.* With $w$ and $G$ constant near $t$, part 2 gives $\dot Y^\dagger = \dot Y\,(1 + w/(R - G))$ there. The factor is at least $1$, so $\dot Y(t) \le 0$ gives $\dot Y^\dagger(t) \le 0$, that is $\dot Y(t) + \dot Q_t(t) \le 0$. Part 3 of the theorem on the augmented-tests page applies, since $R > 0$.

Parts 1 and 2 are the source's Proposition 6 (after Weitzman), equations (24)–(26), and parts 3 and 4 are its simplified tests (27). The source calls $w/(R - G)$ the time premium. Its (27) is stated for constant $G$ and $w$. Part 3 does not need that, while part 4 uses it together with $w \ge 0$ and $R > G$, under which the factor $1 + w/(R - G)$ is positive.

## Depends on

- [Green NNP equals the interest-weighted present value of consumption](green-nnp-equals-the-interest-weighted-present-value-of-consumption.md)
- [The value of time is the discounted stream of exogenous growth in green NNP](the-value-of-time-is-the-discounted-stream-of-exogenous-growth-in-green-nnp.md)
- [One-sided unsustainability tests when technology and prices change over time](one-sided-unsustainability-tests-when-technology-and-prices-change.md)

## Proof depends on

None beyond the pages linked under Depends on.

## Sources

- J. C. V. Pezzey, "One-sided sustainability tests with amenities, and changes in technology, trade and population", *Journal of Environmental Economics and Management* 48(1):613–631, 2004, <https://doi.org/10.1016/j.jeem.2003.10.002>; version of record: Section 3, Proposition 6 (equations (24)–(26)) and its proof, and the simplified tests (27), printed p. 621.
