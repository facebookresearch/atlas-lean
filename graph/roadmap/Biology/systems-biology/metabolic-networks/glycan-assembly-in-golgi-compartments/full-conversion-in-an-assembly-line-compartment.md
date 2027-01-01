# Full conversion in an assembly-line compartment

This page asks when one Golgi-like compartment of enzymes turns every copy of an input oligomer into the same final oligomer. Growth is random and the oligomer leaves after a residence time. The question is how the outcome depends on that time and on the structure of the possible reactions.

**Model.** An oligomer is a rooted tree of monomers of finitely many types. A compartment contains a finite set of enzymes, and each enzyme adds one donor monomer at a specific position of a matching acceptor-substrate. With monomers in excess and oligomers growing independently, growth in a compartment is a continuous-time Markov chain. Its states are oligomers, and its transitions are single-monomer additions, with rates proportional to enzyme concentrations. The oligomer exits after a residence time $T$.

The reachable states from an input oligomer form an acyclic **reaction network**. A state with no outgoing reaction is **terminal**, and a state that is not terminal is an *intermediate*. A *fork* is a state with two or more outgoing reactions. Two paths *reconverge* when they reach a common oligomer. A *truncated reaction* is the exit of an intermediate oligomer from the compartment.

- A **runaway reaction** is an infinite path in the reaction network (unbounded tandem repeats).
- A **divergent reaction** is a fork in the reaction network beyond which paths never reconverge.

**Proposition.** An input oligomer is converted to a single final oligomer with probability tending to one as $T \to \infty$ if and only if the compartment has no runaway and no divergent reactions; for finite $T$, intermediates exit with positive probability (truncated reactions).

## Sources

- A. Jaiman, M. Thattai, "Golgi compartments enable controlled biomolecular assembly using promiscuous enzymes", eLife 9 (2020) e49573, Appendix 2, Remark 1, <https://doi.org/10.7554/eLife.49573>, PMCID PMC7360365.
