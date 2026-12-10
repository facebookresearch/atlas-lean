# Facility-location mechanisms on a pseudometric space

The wanted data consist of
the strategyproofness, group strategyproofness, social-cost approximation, and maximum-cost
approximation predicates, with their defining equivalences.

A mechanism maps finitely many agents' reports to an arbitrary Borel probability measure.
An agent's cost is expected distance from their true location. Strategyproofness forbids
profitable unilateral misreports; group strategyproofness forbids coalitional deviations
with weak gains for all members and a strict gain for some member. A factor-`β` approximation
bounds expected social or maximum cost by `β` times the infimum over facility locations,
at every profile. The maximum is taken before expectation.

The electorate and location space are nonempty; the measurable structure is Borel.
Nonnegative extended costs allow infinite expectations, and using an infimum does not
assume an optimal location is attained. The stronger coalitional convention refines
`FacilityLocation.IsGroupStrategyproof` on deterministic real-line mechanisms, as proved
above. No incentive or approximation guarantee for an arbitrary mechanism is asserted.

## Sources

- Ariel D. Procaccia and Moshe Tennenholtz, *Approximate Mechanism Design without Money*, ACM Transactions on Economics and Computation (2013); Noga Alon, Michal Feldman, Ariel D. Procaccia and Moshe Tennenholtz, *Strategyproof Approximation of the Minimax on Networks*, Mathematics of Operations Research (2010); James Schummer and Rakesh V. Vohra, *Mechanism Design without Money*, Algorithmic Game Theory (2007).
