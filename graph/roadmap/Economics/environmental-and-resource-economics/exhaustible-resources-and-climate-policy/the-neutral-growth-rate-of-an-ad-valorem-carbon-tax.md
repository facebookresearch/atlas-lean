# The neutral growth rate of an ad valorem carbon tax

Consider a competitive resource owner, as in [the resource owner's problem under cash flow and sales taxes](resource-owners-problem-under-cash-flow-and-sales-taxes.md), facing a consumer price $P(t) > 0$ and an ad valorem tax at rate $\tau(t) \in (0, 1)$ on that price. The producer price is then $p = P(1 - \tau)$. Let $i + \pi$ be the owner's discount rate, let $S$ be the stock in situ and $g(S)$ the unit extraction cost, and let $P$, $\tau$ and $S$ be differentiable with $p - g(S) \neq 0$.

**Theorem.**

1. If the producer price satisfies the arbitrage condition $i + \pi = \dot p/\big(p - g(S)\big)$, then

    $$
    \hat P = (i + \pi)\Big(1 - \frac{g(S)}{P(1 - \tau)}\Big) + \frac{\dot\tau}{1 - \tau}.
    $$

2. If in addition the absolute tax wedge $\tau P$ grows at the discount rate, $\hat\tau + \hat P = i + \pi$, then

    $$
    \hat\tau = (i + \pi)\,\frac{g(S)}{P}.
    $$

**Proof.** *Part 1.* From $\dot p = \dot P(1 - \tau) - \dot\tau P$ and the arbitrage condition, $\dot P(1 - \tau) = (i + \pi)\big(P(1 - \tau) - g(S)\big) + \dot\tau P$. Dividing by $P(1 - \tau) > 0$ gives part 1. *Part 2.* Substituting part 1 into $\hat\tau + \hat P = i + \pi$ gives

$$
\dot\tau\Big(\frac1\tau + \frac1{1 - \tau}\Big) = (i + \pi)\frac{g(S)}{P(1 - \tau)},
$$

and the left side equals $\dot\tau/\big(\tau(1 - \tau)\big)$. Multiplying by $1 - \tau$ gives part 2.

The source's condition (17) is the borderline case of ad valorem tax neutrality: the discounted revenue loss per unit extracted is constant over time. Part 2 is its condition (18), derived in its Appendix as (A.11)–(A.17). There, as here, the condition is evaluated along the extraction path that a neutral tax leaves unchanged. The source's extension to wedges that depend on the extraction flow, $\tau = \tau(R, t)$ in (A.18), only replaces $\dot\tau$ by the total time derivative along the path.

## Depends on

- [Resource owner's problem under cash flow and sales taxes](resource-owners-problem-under-cash-flow-and-sales-taxes.md)

## Proof depends on

None beyond the page linked under Depends on.

## Sources

- H.-W. Sinn, "Public policies against global warming: a supply side approach", *International Tax and Public Finance* 15(4):360–394, 2008, <https://doi.org/10.1007/s10797-008-9082-z>; published version: Section 5, equations (17)–(18), printed pp. 379–380; Appendix, "Derivation of (18)", equations (A.11)–(A.18), printed p. 391.
