# Chatterjee-Samuelson linear equilibrium

In the split-the-difference bilateral double auction with independent uniform values, linear bid and ask strategies form an equilibrium in which trade occurs exactly when the buyer's value exceeds the seller's cost by at least one quarter.

**Setting.** Consider the [k-double auction](k-double-auction-model.md) with one buyer, one seller and $k=1/2$: the buyer bids $b$, the seller asks $a$, and if $b\geq a$ they trade at price $(a+b)/2$. The buyer's value $v$ and the seller's cost $c$ are independent and uniformly distributed on $[0,1]$, privately known, and both traders are risk neutral.

**Theorem (Chatterjee and Samuelson 1983).** The strategies

$$ b(v)=\frac23v+\frac1{12},\qquad a(c)=\frac23c+\frac14 $$

form a Bayes-Nash equilibrium. In this equilibrium trade occurs if and only if

$$ v\geq c+\frac14. $$

**Remarks.**

- Buyer types $v<1/4$ and seller types $c>3/4$ never trade, so any bids in their non-trading range are equally good; the linear formulas are one selection.
- For these uniform distributions, the equilibrium attains the Myerson–Satterthwaite second-best gains from trade among Bayesian incentive-compatible, interim individually rational mechanisms that do not run an expected deficit. It does not achieve ex post efficiency.

## Depends on

- [k-double auction](k-double-auction-model.md)

## Proof depends on

- [k-double auction](k-double-auction-model.md)

## Sources

- K. Chatterjee and W. Samuelson, Bargaining under Incomplete Information, Operations Research 31(5) (1983) 835-851: [doi:10.1287/opre.31.5.835](https://doi.org/10.1287/opre.31.5.835).
