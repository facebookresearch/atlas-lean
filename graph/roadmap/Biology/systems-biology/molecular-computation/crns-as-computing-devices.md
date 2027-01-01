# CRNs as computing devices

Fix a chemical reaction network with designated input and output species, an input encoding as initial molecular
counts, and an output read from the counts of the output species (or from the presence of yes/no voting species for
predicates). The network stably computes a function (or decides a predicate) if from every initial state encoding an
input, every reachable state can reach a state from which every reachable state has the correct output. It computes
with bounded error $\varepsilon$ if, under the stochastic (continuous-time Markov chain) semantics, the output read at the
designated halting event or in the limit is correct with probability at least $1 - \varepsilon$; halting and readout
conventions are part of the definition. Time is measured as expected continuous-time Markov chain time to the stated
event. These notions are distinct.

## Depends on

- [Chemical reaction network](../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/reaction-network.md)
- [State after one reaction firing](../stochastic-mass-action-metabolic-control-and-flu/fire.md)
- [Stochastic chemical reaction network](../../../Chemistry/chemical-kinetics/non-explosion-of-stochastic-reaction-networks/stochastic-crn.md)
- [Stochastic mass-action network with nonnegative rate constants](../../../Chemistry/chemical-kinetics/regeneration-of-stochastic-reaction-networks/mass-action.md)
- [Law of the steps driving a stochastic reaction network](../../../Chemistry/chemical-kinetics/non-explosion-of-stochastic-reaction-networks/input-measure-2.md)
- [Jump times of a stochastic reaction network](../../../Chemistry/chemical-kinetics/non-explosion-of-stochastic-reaction-networks/jump-time-2.md)
- [Path of a stochastic reaction network](../../../Chemistry/chemical-kinetics/non-explosion-of-stochastic-reaction-networks/path-2.md)

## Sources

- M. Cook, D. Soloveichik, E. Winfree and J. Bruck, [*Programmability of Chemical Reaction Networks*](https://doi.org/10.1007/978-3-540-88869-7_27), in *Algorithmic Bioprocesses* (Springer, 2009), §2.1: firing and reachability (p. 545), reaction rates and transition probabilities (p. 546, eqs. (1)–(2)), mean step time (p. 546) and volume scaling (p. 547).
- Programmability of Chemical Reaction Networks — M. Cook, D. Soloveichik, E. Winfree, J. Bruck, Sec. 2.1 (stochastic semantics, expected times), Sec. 3 (probability-one output) and Sec. 6.1, Definition 5 (computation with error at most ε). <https://users.cs.duke.edu/~reif/courses/molcomplectures/DNA.HybridizationReactions/ComplexityChemicalReactionNetworks/ComplexityChemicalReactionNetworksBruck.pdf>
- Deterministic function computation with chemical reaction networks — H.-L. Chen, D. Doty, D. Soloveichik, arXiv:1204.4176, Sec. 2.2 (stable decidability of predicates, after Angluin, Aspnes and Eisenstat) and Sec. 2.3 (stable computation of functions). <https://arxiv.org/abs/1204.4176>
