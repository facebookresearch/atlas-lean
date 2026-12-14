# Facility-location mechanism on a metric space

A (randomized) [*facility-location mechanism*](mechanism-3.md) maps reported locations $x \in G^\iota$ of a finite nonempty set $\iota$ of agents in a nonempty pseudometric space $G$, with its Borel $\sigma$-algebra, to a probability distribution over facility locations; [agent $i$'s cost](agent-cost-2.md) is the expected distance from $x_i$ to the facility, in $[0, \infty]$. It is *strategyproof* if no agent lowers its cost by misreporting, the others' reports fixed, [*group strategyproof*](is-strong-group-strategyproof.md) if no coalition can misreport, the others' reports fixed, so that all members weakly gain and some strictly gain, and it has *approximation ratio* $\beta \ge 0$ for social cost (sum of distances) or maximum cost if, on every profile, its expected cost (for maximum cost, the expectation of the maximum) is at most $\beta$ times the infimum of that cost over facility locations.

## Related topics

- [Is Group Strategyproof of is Strong Group Strategyproof](is-group-strategyproof-of-is-strong-grou.md): on deterministic mechanisms on the real line, group strategyproofness in the sense above implies [group strategyproofness](strategyproof-facility-location-on-the-line/is-group-strategyproof.md) in the sense that no coalition can misreport so that every member strictly gains.

## Sources

- Ariel D. Procaccia and Moshe Tennenholtz, "Approximate Mechanism Design without Money", ACM Transactions on Economics and Computation, 2013.
- Noga Alon, Michal Feldman, Ariel D. Procaccia and Moshe Tennenholtz, "Strategyproof Approximation of the Minimax on Networks", Mathematics of Operations Research, 2010.
- James Schummer and Rakesh V. Vohra, "Mechanism Design without Money", Algorithmic Game Theory, Cambridge University Press, 2007.
