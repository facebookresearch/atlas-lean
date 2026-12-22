# Abandonment value of a firm under regime switching

In the [firm cash-flow model with a two-state aggregate shock](regime-switching-cash-flow-model.md), with $\mu < r$, the abandonment value in regime $i \in \{L, H\}$ is linear in the idiosyncratic shock:

$$
A_i(x) = (1 - \tau)\,K_i\,x,
$$

where

$$
K_H = \frac{y_H}{r - \mu} - \frac{\lambda_H\,(y_H - y_L)}{(r - \mu)(r - \mu + \lambda_L + \lambda_H)}, \qquad
K_L = \frac{y_L}{r - \mu} + \frac{\lambda_L\,(y_H - y_L)}{(r - \mu)(r - \mu + \lambda_L + \lambda_H)}.
$$

These functions satisfy the coupled system

$$
r A_i(x) = \mu x A_i'(x) + \tfrac{1}{2}\sigma^2 x^2 A_i''(x) + \lambda_i\bigl[A_j(x) - A_i(x)\bigr] + (1 - \tau)\,x\,y_i, \qquad \{i, j\} = \{L, H\},
$$

which the source uses to derive them. The formula also follows from the definition directly: since $x$ and $y$ are independent, $\mathbb{E}[x_t y_t] = x e^{\mu t}\,\mathbb{E}_i[y_t]$, where $x_t$ is log-normal with mean $x e^{\mu t}$ and $\mathbb{E}_i[y_t] = e^{-\Lambda t} y_i + (1 - e^{-\Lambda t})\bar y$ for the two-state chain, with $\Lambda = \lambda_L + \lambda_H$ and $\bar y = (\lambda_L y_H + \lambda_H y_L)/\Lambda$; integrating against $e^{-rt}$ gives $K_i = \bar y/(r - \mu) + (y_i - \bar y)/(r - \mu + \Lambda)$, which equals the expressions above. The first term of each $K_i$ is the value without regime shifts; the second adjusts it for the possibility of a shift.

## Depends on

- [Firm cash flows driven by an idiosyncratic diffusion and a two-state aggregate shock](regime-switching-cash-flow-model.md)

## Proof depends on

- [Mean of the log-normal distribution](../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/log-normal-distribution/integral-id-log-normal-measure.md)
- [Transition function of the two-state chain](../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-sticky-equal-input-kernel-on-a-finite-state/ctmc-transition-two-state-rate.md)
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)

## Sources

- D. Hackbarth, J. Miao and E. Morellec, "Capital structure, credit risk, and macroeconomic conditions", *Journal of Financial Economics* 82(3):519–550, 2006, [doi:10.1016/j.jfineco.2005.10.003](https://doi.org/10.1016/j.jfineco.2005.10.003), Section 3.1.1, equations (5)–(10).
