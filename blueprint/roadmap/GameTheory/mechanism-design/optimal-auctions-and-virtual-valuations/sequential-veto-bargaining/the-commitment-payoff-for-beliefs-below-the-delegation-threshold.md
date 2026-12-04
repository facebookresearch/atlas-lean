# The commitment payoff for beliefs below the delegation threshold

In [quadratic veto bargaining](quadratic-veto-bargaining-and-its-static-delegation-problem.md) with $\bar v \le 1$, under Assumption 1 and EqmExists, Proposer approximately achieves his commitment payoff for the belief $F_{[\underline v, c^*]}$.

## Proof sketch

In the equilibrium used, Proposer may first propose $0$, accepted by the types below $c^*/2$, and then $c^*$, accepted by the rest; for patient players this path gives approximately the payoff of the delegation set $[c^*, 1]$, which coincides with $\{c^*\}$ under this belief. Sequential rationality of the second offer under the belief $F_{[c^*/2, c^*]}$ follows from [the static bound](the-static-optimum-bounds-every-proposer-commitment-payoff.md) and [conditional optimality of interval delegation](interval-delegation-stays-optimal-for-truncated-beliefs.md), and a rejection of $c^*$ leads Proposer to believe the type is $c^*$ and to offer only higher actions.

## Depends on

- [Quadratic veto bargaining and its static delegation problem](quadratic-veto-bargaining-and-its-static-delegation-problem.md)

## Proof depends on

- [The static optimum bounds every proposer commitment payoff](the-static-optimum-bounds-every-proposer-commitment-payoff.md)
- [Interval delegation stays optimal for truncated beliefs](interval-delegation-stays-optimal-for-truncated-beliefs.md)

## Sources

- S. Nageeb Ali, Navin Kartik and Andreas Kleiner, "Sequential Veto Bargaining With Incomplete Information", Econometrica 91(4) (2023), 1527–1562, doi:10.3982/ECTA20658, Section 4.3, Lemma 3 (p. 1538); proof in Appendix B.1 (pp. 1552–1553).
