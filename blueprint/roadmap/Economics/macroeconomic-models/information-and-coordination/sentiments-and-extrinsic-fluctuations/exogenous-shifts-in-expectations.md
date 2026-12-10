# Exogenous shifts in expectations

In the setting of [perfect communication rules out extrinsic fluctuations](perfect-communication-rules-out-extrinsic-fluctuations.md), fix a period $t$, let $\log A_i = a_i + \bar a_t$ with the cross-sectional mean of $a_i$ equal to $0$, and let
$y^*_j$ be island $j$'s output in the perfect-information rational-expectations benchmark, a function of $(A_i, A_j)$ for the match $(i, j)$. In the source's
non-rational-expectations variant, each island's forecast of its partner's log output is the ad hoc belief

$$\hat{\mathbb E}_i[\log y_j] = \log y^*_j + \zeta_t,$$

with an exogenous shock $\zeta_t$, and each island's output satisfies the best-response condition (8) with this forecast in place of the rational one,

$$\log y_i = (1 - \alpha)f_i + \alpha\,\hat{\mathbb E}_i[\log y_j] .$$

Let $\log Y_t = \int\log y_i\,di$ and $\log B_t = \int\hat{\mathbb E}_i[\log y_{m(i)}]\,di$.

**Proposition 5.** Up to constants,

$$\log Y_t = \Phi\bar a_t + \alpha\zeta_t,\qquad \log B_t = \Phi\bar a_t + \zeta_t,\qquad \Phi = \frac{1}{1 - \vartheta},$$

with the same coefficients as in the [composite sentiment shock](a-composite-sentiment-shock.md), where $\zeta_t$ plays the role of $\bar\xi_t$.

*Proof.*

- *The benchmark.* With perfect information each island knows its partner's output, so Proposition 2 applies, with $\bar a$ replaced by the cross-sectional mean
    $\bar a_t$ of $\log A_i$: $\int\log y^*_{m(i)}\,di = \int\log y^*_i\,di = \kappa + \Phi\bar a_t$.

- *Aggregation.* Averaging the forecasts gives $\log B_t = \kappa + \Phi\bar a_t + \zeta_t$. Averaging the best-response condition, with $\int f_i\,di = \kappa + \Phi\bar a_t$, gives

    $$\log Y_t = (1 - \alpha)(\kappa + \Phi\bar a_t) + \alpha\log B_t = \kappa + \Phi\bar a_t + \alpha\zeta_t .$$

    $\square$

The source states Proposition 5 for the equilibrium of this variant, with equilibrium redefined to take the ad hoc beliefs as given, and proves it by
these steps in its Appendix A. Its observational-equivalence discussion is not stated here.

## Depends on

- [Perfect communication rules out extrinsic fluctuations](perfect-communication-rules-out-extrinsic-fluctuations.md)
- [A composite sentiment shock](a-composite-sentiment-shock.md)

## Proof depends on

None.

## Sources

- G.-M. Angeletos and J. La'O, "Sentiments", *Econometrica* 81(2):739–779, 2013, <https://doi.org/10.3982/ecta10008>, Section 5, equation (11), Proposition 5 and footnotes 20–21 (pp.755–756), and Appendix A, the proof of Proposition 5 (p.774).
