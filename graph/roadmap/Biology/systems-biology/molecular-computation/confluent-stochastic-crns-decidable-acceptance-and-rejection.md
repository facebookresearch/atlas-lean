# Confluent stochastic CRNs have decidable acceptance and rejection

**Theorem (Consequence of Cook, Soloveichik, Winfree and Bruck, §4, pp. 8 and 10).** Fix a stochastic chemical reaction network with finitely many species and reactions and two distinct designated species, YES and NO. Suppose an algorithm maps each input to its initial molecule-count state. Assume confluence for these outputs: no input has both a reachable state containing YES and a reachable state containing NO. Reachability is by a finite sequence of enabled firings, possibly empty; a firing is enabled when the state contains all its required reactant molecules, whatever its propensity. An input is accepted if YES is reachable in this sense, rejected if NO is reachable, and has no output if neither is reachable. The set of accepted inputs and the set of rejected inputs are both decidable.

To decide membership in either set, compute the input's initial state and apply the species-producibility decision procedure to the corresponding output species.

## Depends on

- [CRNs as computing devices](crns-as-computing-devices.md)

## Proof depends on

- [Species producibility in stochastic CRNs is decidable](stochastic-crn-species-producibility-decidable.md)

## Sources

- M. Cook, D. Soloveichik, E. Winfree and J. Bruck, *Programmability of Chemical Reaction Networks*, §4, p. 8 (confluence) and p. 10 (decidability of YES and NO producibility). <https://users.cs.duke.edu/~reif/courses/molcomplectures/DNA.HybridizationReactions/ComplexityChemicalReactionNetworks/ComplexityChemicalReactionNetworksBruck.pdf>
