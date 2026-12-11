# The planner's emissions condition is decentralized by a Pigouvian tax

Work in the [cumulative-emissions climate–economy model](cumulative-emissions-model-and-hamiltonian-first-order-conditions.md), with effective labour $\hat L = e^{(n+g)t}$ and aggregate output $Q = \hat L\,\hat q(\hat k, E, T)$. In the source's decentralization, competitive firms take an emissions tax $\tau$ as given and choose emissions to maximize profit. The emissions-dependent part of profit is $Q - \tau E$, so the firm's first-order condition for emissions is $\partial Q/\partial E = \tau$.

**Theorem.**

At any time, let $\hat c > 0$, $E$, $\hat k$, $T$ and $\lambda_S$ be given, and set the tax $\tau = \lambda_S\, e^{(n+g)t}\, \hat c^{\eta}$. Then the firm's condition $\partial Q/\partial E = \tau$ holds if and only if $\lambda_S = \hat c^{-\eta}\hat q\,(\phi - \varphi E)$, which is the planner's condition from part 1 of the model page.

**Proof.** Since $\hat L$ does not depend on $E$, $\partial Q/\partial E = \hat L\,\hat q\,(\phi - \varphi E)$. So $\partial Q/\partial E = \tau$ reads

$$
e^{(n+g)t}\hat q(\phi - \varphi E) = \lambda_S e^{(n+g)t}\hat c^{\eta}.
$$

Dividing by $e^{(n+g)t}\hat c^{\eta} > 0$ gives the claimed equivalence.


So, along a path on which the planner's first-order conditions hold, the tax with $\lambda_S$ taken from that path aligns the firm's emissions choice with the planner's. The source's household problem of its Appendix A and its comparison of the household and planner rules are not reproduced here.

## Expansion

Statement prerequisites:

- [The cumulative-emissions climate–economy model and its first-order conditions](cumulative-emissions-model-and-hamiltonian-first-order-conditions.md)

Proof prerequisites:

None beyond the page linked under Depends on.

## Sources

- S. Dietz and F. Venmans, "Cumulative carbon emissions and economic policy: in search of general principles", *Journal of Environmental Economics and Management* 96:108–129, 2019, <https://doi.org/10.1016/j.jeem.2019.04.003>; published version (open access) hosted by the authors' institution: Appendix A, printed pp. 124–125.
