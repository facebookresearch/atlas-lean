# Hotelling arbitrage conditions under resource taxes

Consider the [resource owner's problem under cash flow and sales taxes](resource-owners-problem-under-cash-flow-and-sales-taxes.md) with a constant sales tax factor $\theta \in (0, 1]$.

**Theorem.** Let $(R, S, \lambda)$ satisfy the stationarity system on an open interval on which $P$, $S$ and $\lambda$ are differentiable, $\dot S = -R$, and $\theta P - g(S) \ne 0$. Then on that interval

$$
i + \pi - \hat\theta^\ast = \frac{\dot P}{P - g(S)/\theta}.
$$

In particular:

1. *Changing cash flow tax, no sales tax* ($\theta = 1$): $i + \pi - \hat\theta^\ast = \dot P/(P - g(S))$.
2. *Constant sales tax, constant cash flow tax* ($\hat\theta^\ast = 0$): $i + \pi = \dot P/(P - g(S)/\theta)$.
3. *No taxes* ($\theta = 1$, $\hat\theta^\ast = 0$): $i + \pi = \dot P/(P - g(S))$, the Hotelling rule with expropriation hazard; a cash flow tax at a constant rate leaves it unchanged.

**Proof.** Differentiating the stationarity condition and using $\dot S = -R$ gives $\dot\lambda = \theta^\ast(0)\big(\theta \dot P + g'(S) R\big)$. Equating with the canonical equation and cancelling $\theta^\ast(0) g'(S) R$ gives

$$
\theta^\ast(0)\theta\dot P = (i + \pi - \hat\theta^\ast)\lambda = (i + \pi - \hat\theta^\ast)\,\theta^\ast(0)\big(\theta P - g(S)\big).
$$

Dividing by $\theta^\ast(0)\theta > 0$ and by $P - g(S)/\theta \ne 0$ gives the identity.

The theorem is an identity for paths satisfying the stationarity system; it does not assert that an optimal plan exists or satisfies the system. For given $i$, $\pi$, $P$ and $S$ with $P - g(S) > 0$, the identity in case 1 requires a larger $\dot P$ when $\hat\theta^\ast < 0$, that is, when the cash flow tax rate rises over time; the source interprets this as steeper price and extraction paths, the *green paradox*. In case 2, if $i + \pi > 0$, $g(S) > 0$, $\theta < 1$ and $P - g(S)/\theta > 0$, then $0 < P - g(S)/\theta < P - g(S)$, so a constant sales tax requires a smaller $\dot P$ than no tax.

## Depends on

- [Resource owner's problem under cash flow and sales taxes](resource-owners-problem-under-cash-flow-and-sales-taxes.md)

## Proof depends on

None.

## Sources

- H.-W. Sinn, "Public policies against global warming: a supply side approach", *International Tax and Public Finance* 15(4):360–394, 2008, <https://doi.org/10.1007/s10797-008-9082-z>; published version (open access at the publisher): equations (7), (14) and (16) with footnotes 19 and 23, which derive them from the Appendix conditions (A.3) and (A.4), and the discussion of the green paradox in Section 5.
