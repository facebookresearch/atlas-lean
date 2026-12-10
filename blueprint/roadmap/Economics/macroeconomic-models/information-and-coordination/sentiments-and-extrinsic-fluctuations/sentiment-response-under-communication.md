# Sentiment response under communication

In the setting of [sentiment shocks with imperfect communication](sentiment-shocks-with-imperfect-communication.md), consider the source's communication economy. Islands are split into two equal groups,
North and South, with productivities $a_N = \log A_N$ and $a_S = \log A_S$ that are i.i.d. normal with variance $\sigma_A^2 > 0$, common within each group. Partially informed
islands of the North see the signals $x^1_N = a_S + \varepsilon_N$ and $x^2_N = x^1_S + \xi$, and those of the South see $x^1_S = a_N + \varepsilon_S$ and $x^2_S = x^1_N + \xi$, with $\varepsilon_N, \varepsilon_S \sim N(0, \sigma_\varepsilon^2)$ and
$\xi \sim N(0, \sigma_\xi^2)$, all independent and $\sigma_\varepsilon, \sigma_\xi > 0$. In period $t$ each island is of one of the source's types: uninformed matched with uninformed of its group ($U$), uninformed
matched with partially informed of its group ($U^+$), partially informed matched with uninformed of its group ($P$), partially informed matched with partially
informed of the other group ($P^+$), or fully informed matched with fully informed of its group ($F$), and it knows its type in stage 1. The type distribution is
given and does not depend on $\xi$; let $\mu_t$ be the fraction of islands of type $P^+$.

**Proposition 6, part (ii), for log-linear strategies.** In the equilibrium in which each type's log output is log-linear in its information, there is
$\Phi > 0$, independent of $t$, with

$$\frac{\partial\log Y_t}{\partial\xi} = \Phi\mu_t\quad\text{for all }t .$$

The source states Proposition 6 for the fraction of "exuberant" islands, defined in its statement as the partially informed islands; its proof of part (ii) uses the fraction of partially informed islands matched with partially informed ones. The page assumes log-linear strategies and takes $\mu_t$ to be that fraction. Part (i) and the source's figure and discussion are not stated here.

## Depends on

- [Sentiment shocks with imperfect communication](sentiment-shocks-with-imperfect-communication.md)
- [Perfect communication rules out extrinsic fluctuations](perfect-communication-rules-out-extrinsic-fluctuations.md)

## Proof depends on

None.

## Sources

- G.-M. Angeletos and J. La'O, "Sentiments", *Econometrica* 81(2):739–779, 2013, <https://doi.org/10.3982/ecta10008>, Section 6, the setup, the results paragraph and Proposition 6 (pp.758–759), and Appendix A, the proof of Proposition 6 with (26) (pp.774–775).
