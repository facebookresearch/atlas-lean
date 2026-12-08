# The proposer approximately achieves his commitment payoff without commitment

In [quadratic veto bargaining](quadratic-veto-bargaining-and-its-static-delegation-problem.md) with $\bar v \le 1$, under Assumption 1 and EqmExists, Proposer approximately achieves his commitment payoff $U(F)$: for every $\varepsilon > 0$ there is $\underline\delta < 1$ such that for all $\delta > \underline\delta$ some equilibrium gives Proposer at least $U(F) - \varepsilon$.

## Proof sketch

The argument is an induction on beliefs $F_{[\underline v, c]}$ starting from [the base belief](the-commitment-payoff-for-beliefs-below-the-delegation-threshold.md) $c = c^*$. If the commitment payoff is approximately achieved for $F_{[\underline v, c]}$, let $a > c$ make type $c$ indifferent between accepting $a$ now and the corresponding continuation; then for $c'$ slightly above $c$, a proposal of $a$ under the belief $F_{[\underline v, c']}$ is rejected exactly by the types in $[\underline v, c]$, by single crossing of Vetoer's expected utility differences and the fact that types near $a$ prefer $a$ now to their ideal action later. Accepting types obtain an action above what [conditional optimality](interval-delegation-stays-optimal-for-truncated-beliefs.md) assigns them, so this leapfrogging option gives Proposer approximately $U(F_{[\underline v, c']})$, and the induction reaches $c = \bar v$ with a uniform $\varepsilon$.

## Depends on

- [Quadratic veto bargaining and its static delegation problem](quadratic-veto-bargaining-and-its-static-delegation-problem.md)

## Proof depends on

- [The static optimum bounds every proposer commitment payoff](the-static-optimum-bounds-every-proposer-commitment-payoff.md)
- [Interval delegation stays optimal for truncated beliefs](interval-delegation-stays-optimal-for-truncated-beliefs.md)
- [The commitment payoff for beliefs below the delegation threshold](the-commitment-payoff-for-beliefs-below-the-delegation-threshold.md)

## Sources

- S. Nageeb Ali, Navin Kartik and Andreas Kleiner, "Sequential Veto Bargaining With Incomplete Information", Econometrica 91(4) (2023), 1527–1562, doi:10.3982/ECTA20658, Section 4.3, Theorem 1 (p. 1537); proof in Appendix B.1 (pp. 1553–1557).
