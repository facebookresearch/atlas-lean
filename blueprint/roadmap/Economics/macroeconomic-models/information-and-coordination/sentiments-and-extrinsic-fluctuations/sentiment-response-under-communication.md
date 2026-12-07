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

*Proof.*

- *Types other than $P^+$.* Within a group productivity is common, so $U$, $U^+$, $P$ and $F$ islands know their partner's productivity. Output $f_g$ for both islands
    of the match, with $f_g = \kappa + a_g/(1 - \vartheta)$ for group $g$, solves condition (8) when each knows the other's output. For $U$ and $F$ matches each island knows its partner's output;
    for a $U^+$–$P$ match, the $U^+$ island's output depends only on $a_g$, so the $P$ island's best response does not depend on its signals and the two outputs are
    $f_g$. None of these depends on $\xi$.

- *A $P^+$ match.* A North and a South $P^+$ island face the two-signal structure of the linked page with $u^1 = \varepsilon$ and $u^2 = 0$: $x^1_N$ is independent of
    $x^2_N - a_N = \varepsilon_S + \xi$. The derivation there goes through with $\gamma_2 = 0$, so $k_1 + k_\xi = 1$: then $1 - k_1 - \alpha k_\xi = k_\xi(1 - \alpha) > 0$ and

    $$1 - \alpha k_\xi - \alpha^2k_1 = (1 - \alpha)(1 + \alpha - \alpha k_\xi) > 0,$$

    and the identity giving $r < \alpha$ still holds. So $P^+$ output is $\varphi_aa_g + \varphi_1x^1_g + \varphi_2x^2_g$ with $\varphi_2 > 0$.

- *Aggregation.* Half of the $P^+$ islands are in each group, and $x^2_g$ moves one for one with $\xi$, so $\log Y_t$ depends on $\xi$ only through $\mu_t\varphi_2\xi$. Put $\Phi = \varphi_2$. $\square$

The source states Proposition 6 for the fraction of "exuberant" islands, defined in its statement as the partially informed islands; its proof of part (ii)
uses the fraction of partially informed islands matched with partially informed ones, and this page reads $\mu_t$ that way. Part (i), the rise and fall of
$\mu_t$, is not stated here: the meeting probabilities of the source's matching technology are not specified, so the law of motion of the type distribution is
not determined. The source's figure and discussion are not stated here.

## Depends on

- [Sentiment shocks with imperfect communication](sentiment-shocks-with-imperfect-communication.md)
- [Perfect communication rules out extrinsic fluctuations](perfect-communication-rules-out-extrinsic-fluctuations.md)

## Proof depends on

None.

## Sources

- G.-M. Angeletos and J. La'O, "Sentiments", *Econometrica* 81(2):739–779, 2013, <https://doi.org/10.3982/ecta10008>, Section 6, the setup, the results paragraph and Proposition 6 (pp.758–759), and Appendix A, the proof of Proposition 6 with (26) (pp.774–775).
