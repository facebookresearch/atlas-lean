# Species producibility in stochastic CRNs is decidable

**Theorem (Cook, Soloveichik, Winfree and Bruck, §4, pp. 8–10).** Given a stochastic chemical reaction network with finitely many species and reactions, an initial molecule-count state, and a designated species, it is decidable whether finitely many enabled firings can reach a state containing at least one molecule of that species. A firing is enabled when the state contains all its required reactant molecules; propensities are ignored. The other species' counts are unrestricted. In the vector addition formulation, the question is whether a walk can enter the region in which the designated coordinate is positive.

## Depends on

- [CRNs as computing devices](crns-as-computing-devices.md)

## Proof depends on

- [Catalyst-free CRN firings are vector additions](catalyst-free-crn-firings-as-vector-additions.md)

## Sources

- M. Cook, D. Soloveichik, E. Winfree and J. Bruck, *Programmability of Chemical Reaction Networks*, §4, p. 8 (producibility as reachability of a region) and p. 10 (decidability for stochastic CRNs, including catalytic reactions). <https://users.cs.duke.edu/~reif/courses/molcomplectures/DNA.HybridizationReactions/ComplexityChemicalReactionNetworks/ComplexityChemicalReactionNetworksBruck.pdf>
