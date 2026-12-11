# Serial dictatorship obviously implements stable matching when women agree

In a two-sided matching market, suppose every woman ranks all men by the same strict order $m_1, m_2, \dots, m_k$, and finds every man acceptable. Then, for every profile of men's lists, there is exactly one stable matching. The men-optimal stable matching rule is OSP-implementable, in the sense of [extensive-form matching mechanisms](extensive-form-matching-mechanisms-and-obvious-strategy-proofness.md), by the sequential serial dictatorship:

- ask $m_1$ for his most preferred acceptable woman, if any, and assign her to him;
- ask $m_2$ the same among the women not yet assigned;
- continue in this order.

## Depends on

- [Extensive-form matching mechanisms and obvious strategy-proofness](extensive-form-matching-mechanisms-and-obvious-strategy-proofness.md)

## Proof depends on

None beyond the statement prerequisites.

*The stable matching is the serial dictatorship outcome.* Let $\mu$ be stable, and suppose $m_1, \dots, m_{j-1}$ get their serial dictatorship partners in $\mu$.

- If $m_j$ ranks an acceptable woman $w$, not taken by $m_1, \dots, m_{j-1}$, above his partner in $\mu$ (or has no partner), then $w$ is single or matched to a later man. As every woman ranks $m_j$ above all later men and finds him acceptable, $(m_j, w)$ blocks $\mu$.
- Individual rationality excludes an unacceptable partner. So $m_j$ gets his most preferred acceptable remaining woman, or none.
- By induction, $\mu$ is the serial dictatorship outcome. That outcome is stable, since each man prefers his partner to every woman still available at his turn, and the earlier-taken women hold men they rank higher. So it is the unique stable matching, and in particular the men-optimal one.

*The mechanism.* The tree has one level per man. At the level of $m_j$, each node reached by the earlier answers has one outgoing edge for each remaining woman $w$, carrying the lists whose best acceptable remaining woman is $w$, and one edge for the lists with none. Each man is asked once, so these sets partition $P(W)$, as required. The leaves carry the resulting matchings, so the mechanism implements the rule.

*Obvious strategy-proofness.* At $m_j$'s node, a truthful answer gives $m_j$ his best acceptable remaining woman (or nobody, if none is acceptable), whatever the later men do. Any other answer gives him another remaining woman or nobody. So his worst truthful outcome is at least his best deviating outcome.

## Sources

- Itai Ashlagi and Yannai A. Gonczarowski, "Stable matching mechanisms are not obviously strategy-proof", Journal of Economic Theory (2018), as numbered in the authors' arXiv version (v5), Section 3, Example 1. <https://doi.org/10.1016/j.jet.2018.07.001>
