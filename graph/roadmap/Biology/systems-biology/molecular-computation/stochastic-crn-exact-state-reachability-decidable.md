# Exact-state reachability in stochastic CRNs is decidable

**Theorem (Cook, Soloveichik, Winfree and Bruck, §4, pp. 8–10).** Given a stochastic chemical reaction network with finitely many species and reactions, and two states $x$ and $y$ specified by their nonnegative integer molecule counts, it is decidable whether a finite sequence of enabled firings takes $x$ to $y$. A firing is enabled when the state contains all its required reactant molecules. The target specifies the count of every species, not just the presence of a designated species.

## Depends on

- [CRNs as computing devices](crns-as-computing-devices.md)

## Proof depends on

- [Catalyst-free CRN firings are vector additions](catalyst-free-crn-firings-as-vector-additions.md)

## Sources

- M. Cook, D. Soloveichik, E. Winfree and J. Bruck, *Programmability of Chemical Reaction Networks*, §4, p. 8 (vector addition system reachability) and p. 10 (elimination of instantaneous catalysts for reachability). <https://users.cs.duke.edu/~reif/courses/molcomplectures/DNA.HybridizationReactions/ComplexityChemicalReactionNetworks/ComplexityChemicalReactionNetworksBruck.pdf>
