# The conditional guarantee for prescient advisories

The target is the safety case of Theorem 1 of Li et al. Fix a GR(1) specification $\psi=\psi^{\rm env}\to\psi^{\rm sys}$ and a response time $T\ge 1$ in rounds. For realizable $\psi$ the requested output is a fully autonomous controller satisfying $\psi$.

For unrealizable $\psi$, the construction assumes a single counterstrategy graph covering the ways to force a violation. The counterstrategy is optimal in the sense of forcing a violation as quickly as possible. Every failure-prone vertex must be at least $T$ steps from every initial vertex. The construction calls for an automatic controller satisfying

$$
(\phi\wedge\psi^{\rm env})\to\psi^{\rm sys}
$$

and an advisory controller setting $\mathit{auto}$ to false exactly on a violation of a mined transition assumption. For their composition with the human operator, the four requested properties are monitoring, $T$-prescience, minimal intervention for the sum of the selected edge weights, and conditional correctness. This is a target for the construction, not an unconditional safety claim about the human operator.

## Depends on

- [The GR(1) game for advisory synthesis](gr1-games-and-realizability.md)
- [Finite-memory counterstrategy graph](finite-memory-counterstrategy-graph.md)
- [Safety failure labels on a counterstrategy graph](safety-failure-labels-and-condensation.md)
- [Mining environment assumptions by a cut](mining-environment-assumptions-by-a-cut.md)
- [Human-in-the-loop controller model](../human-in-the-loop-controller-model.md)
- [Advisory and handoff criteria for human-in-the-loop controllers](../advisory-handoff-contract-criteria.md)

## Proof depends on

None.

## Expansion

- Conditions for the existence of a minimum cut consisting only of original edges.
- Observability of the mined transition predicates.
- Realizability of the strengthened specification $(\phi\wedge\psi^{\rm env})\to\psi^{\rm sys}$.
- Monitoring, $T$-prescience, minimal intervention and conditional correctness of the composition.

## Related results

- [Reachability and safety games are positionally determined and solvable in linear time](../../../../TheoryOfComputation/omega-automata-and-games/muller-rabin-and-streett-games/reachability-and-safety-games.md)
- [Attractor](../../../../TheoryOfComputation/omega-automata-and-games/parity-games/attractor.md)
- [The complement of an attractor is a trap](../../../../TheoryOfComputation/omega-automata-and-games/parity-games/is-trap-compl-attractor.md)
- [The trap strategy stays in the trap](../../../../TheoryOfComputation/omega-automata-and-games/parity-games/trap-strategy-stays.md)

## Related topics

- [Interactive device state machines](../../../../ComputerScience/program-logics-and-verification/interactive-device-state-machines.md)

## Sources

- W. Li, D. Sadigh, S. S. Sastry and S. A. Seshia, [*Synthesis for Human-in-the-Loop Control Systems*](https://sites.bu.edu/depend/files/2017/02/hilp-tacas14.pdf#page=5), TACAS 2014, §3.3, pp. 5–6, §§5.1–5.2, pp. 9–12, Theorem 1, Algorithm 1 and footnotes 6–7, pp. 11–12 (authors' pagination).
