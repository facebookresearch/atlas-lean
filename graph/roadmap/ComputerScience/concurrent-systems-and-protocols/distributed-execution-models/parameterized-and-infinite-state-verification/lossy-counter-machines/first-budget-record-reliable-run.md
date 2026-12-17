# First budget records certify reliable runs

Let $M$ be a counter machine with designated location $\ell_{\mathrm{init}}$, and consider an infinite lossy run of its bankruptcy-restart machine from its designated start. Suppose the sum of its counters has no finite upper bound along the run. The run visits $\ell_1$ infinitely often. Let $B_i$ be the value of the budget counter $B$ at visit $i$, counting the initial configuration as visit $0$. Then $B_0=0$ and $B_{i+1}\leq B_i+1$ for every $i\geq 0$. For each positive integer $k$, there is a first visit $i$ with $B_i=k$. The preceding visit has $B_{i-1}=k-1$, and the segment between these visits uses no losses. Take the subsegment beginning upon entry into $\ell_{\mathrm{init}}$ and ending immediately before the step into $\ell_{\mathrm{bankrupt}}$. Forgetting $B$ and contracting each two-instruction replacement to its original instruction yields a finite reliable run of $M$ from $\ell_{\mathrm{init}}$ with all counters zero to a configuration whose original counters sum to $k$.

## Depends on

- [Lossy counter machines](lossy-counter-machines.md)
- [The bankruptcy-restart counter machine](bankruptcy-restart-machine.md)
- [A counter machine on a budget](counter-machine-on-a-budget.md)

## Proof depends on

None.

## Sources

- Philippe Schnoebelen, "Lossy Counter Machines Decidability Cheat Sheet", Reachability Problems (RP 2010), LNCS, 2010, doi:10.1007/978-3-642-15349-5_4, Section 7.4, proof of Proposition 7.5, reverse implication.
