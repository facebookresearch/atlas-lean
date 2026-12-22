# Contract decomposition for protocol synthesis

The goal is to split a protocol specification into local assumptions and guarantees, synthesize a finite-state controller for each component and verify the combined behaviour against the original specification. The local problems concern reactive design specifications, and the interfaces include typestate protocols and I/O automaton traces.

## Expansion

1. Define contract saturation, refinement, conjunction, parallel composition and quotient on a common space of behaviours, with the conditions for consistency and compatibility and the adjunction between composition and quotient.
2. Identify hypotheses and a strategy extraction rule that ensure a legal response at every required step, including at the first stored rank, and distinguish the input timing of Mealy and Moore controllers.
3. Find a proved bound on symbolic steps for synthesis in terms of the state count and the numbers of environment and system recurrence tests, separating controller extraction from the realizability test.
4. State how to check object protocols under subclassing and aliasing, distinguishing method contracts from restrictions on operation sequences.
5. Give conditions under which composing the local implementations refines the global specification and prevents a component from meeting its obligations merely by falsifying its assumptions.

## Depends on

- [Assume–guarantee specifications for reactive designs](reactive-design-specification.md)
- [From a reactive design specification to game data](reactive-design-game-translation.md)
- [Stored sets in the GR(1) iteration](stored-gr1-iterates.md)
- [Counter and transition relation for GR(1) extraction](gr1-counter-transition-relation.md)
- [Realizability of specifications over infinite words](../../../../TheoryOfComputation/omega-automata-and-games/reactive-synthesis/realizability-of-specifications-over-infinite.md)
- [Mealy machine](../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/sequential-transducers-mealy-and-moore-machines/mealy-machine.md)
- [Moore machine](../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/sequential-transducers-mealy-and-moore-machines/moore-machine.md)
- [Automata and trace inclusion](../../completeness-of-simulation-methods/forward-and-backward-simulations/automata-and-trace-inclusion.md)
- [Typestate automata and protocol conformance](typestate-automata-and-protocol-conformance.md)
- [Behavioural subtyping preserves client correctness](../behavioural-subtyping-preserves-client.md)
- [Input/output automata, strong compatibility, and parallel composition](../../completeness-of-simulation-methods/io-automata-and-assume-guarantee/io-automata-and-compatibility.md)

## Proof depends on

- [Soundness of alias-aware typestate abstract interpretation](soundness-of-typestate-abstract-interpretation.md)
- [Abadi–Lamport circular assume–guarantee composition theorem](../../completeness-of-simulation-methods/io-automata-and-assume-guarantee/abadi-lamport-circular-assume-guarantee-theorem.md)

## Related topics

- [The GR(1) winning region as a nested fixpoint](../../../../TheoryOfComputation/omega-automata-and-games/reactive-synthesis/the-gr-1-winning-region-as-a-nested-fixpoint.md)
- [GR(1) synthesis](../../../../TheoryOfComputation/omega-automata-and-games/reactive-synthesis/gr-1-synthesis.md)
- [Compositional substitutivity of I/O automaton traces](../../completeness-of-simulation-methods/io-automata-and-assume-guarantee/compositional-substitutivity-of-io-automata-traces.md)
- [Refinement mappings prove implementation](../refinement-mappings-prove-implementation.md)

## Sources

- N. Piterman, A. Pnueli and Y. Sa'ar, [*Synthesis of Reactive(1) Designs*](https://www.cse.chalmers.se/~piterman/publications/2006/PPS06.pdf), VMCAI 2006, author copy, §§2.1–2.2, 3.2 and 4, PDF pp. 3–4 and 7–9 (local game and extraction definitions only). [Springer edition](https://doi.org/10.1007/11609773_24), LNCS 3855, pp. 364–380 (not read; unverified).
- For contract algebra: A. Benveniste, B. Caillaud, D. Nickovic, R. Passerone, J.-B. Raclet, P. Reinkemeier, A. Sangiovanni-Vincentelli, W. Damm, T. A. Henzinger and K. G. Larsen, [*Contracts for System Design*](https://doi.org/10.1561/1000000053), Foundations and Trends in Electronic Design Automation 12(2–3), 2018, pp. 124–400 (not read; unverified).
- For object protocols: R. DeLine and M. Fähndrich, [*Typestates for Objects*](https://doi.org/10.1007/978-3-540-24851-4_21), ECOOP 2004, LNCS 3086, pp. 465–490 (not read; unverified).
- For aliasing: S. J. Fink, E. Yahav, N. Dor, G. Ramalingam and E. Geay, [*Effective typestate verification in the presence of aliasing*](https://doi.org/10.1145/1348250.1348255), ACM Transactions on Software Engineering and Methodology 17(2), 2008, article 9 (not read; unverified).
