# Positive almost-sure termination of quantum while programs is Σ⁰₂-complete

For the same mixed classical–quantum while language, deciding whether a program has finite expected running time from a given state is $\Sigma^0_2$-complete, and deciding it for every initial state is $\Pi^0_3$-complete.

**Setting (Avanzini, Moser, Péchoux and Perdrix).** The language is the one of [almost-sure termination of quantum while programs](almost-sure-termination-of-quantum-programs.md): statements built from $\mathtt{skip}$, assignments to Boolean and natural-number (nonnegative integer) variables, with truncated subtraction, sequencing, conditionals, while loops, applications of the named Clifford+T gates $I, X, Y, Z, H, S, \mathit{CNOT}, T$ to tuples of qubits, and computational-basis measurements into Boolean variables. A state is a classical store together with a density matrix whose entries are algebraic numbers given exactly (the source uses Cohn's representation). A configuration $(C, \sigma)$ is *positively almost surely terminating*, $(C, \sigma) \in \mathrm{PAST}$, if its expected derivation length (the expected number of reduction steps until termination) is finite, and $C \in \mathrm{UPAST}$ if $(C, \sigma) \in \mathrm{PAST}$ for every such state $\sigma$. Every positively almost surely terminating configuration is almost surely terminating, and not conversely.

**Theorem (Avanzini, Moser, Péchoux and Perdrix).** $\mathrm{PAST}$ is $\Sigma^0_2$-complete, and $\mathrm{UPAST}$ is $\Pi^0_3$-complete.

## Depends on


- [Almost-sure termination of quantum while programs is Π⁰₂-complete](almost-sure-termination-of-quantum-programs.md)
- [Unitary evolution and elementary gates](../../../../QuantumInformation/quantum-foundations/unitary-evolution-and-elementary-gates.md)
- [Density matrices, pure states and reduced states](../../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [The arithmetical class Σₙ](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [The arithmetical class $\Pi_n$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Reduction semantics of the Clifford+T while language](clifford-t-while-semantics.md)

## Proof depends on


- [A decidable truncation test characterizes finite quantum runtime](quantum-past-truncation-criterion.md)
- [Well-formed Clifford+T initial states are effectively enumerable](clifford-t-initial-state-enumeration.md)
- [A bounded Clifford+T command produces a fair bit from any initial state](hadamard-measurement-fair-coin.md)

## Expansion

The [truncation test](quantum-past-truncation-criterion.md) gives the $\exists c\,\forall n$ membership formula for $\mathrm{PAST}$ with a decidable comparison. Applying it to every state in the [effective enumeration of initial states](clifford-t-initial-state-enumeration.md) gives the $\forall i\,\exists c\,\forall n$ formula for $\mathrm{UPAST}$, with a bound that may depend on the state indexed by $i$. If inputs range over finite ambient extensions, their finite context codes can be included in the same universal block.

The [fair-coin command](hadamard-measurement-fair-coin.md) resets a qubit to $|0\rangle$, applies $H$, and measures it. The remaining hardness steps are to give and verify the adaptations of Kaminski and Katoen's Theorems 8 and 10 for the fixed-input and universal cases, respectively. In particular, the adaptations must show that replacing classical coin tosses with this command preserves and reflects finiteness of expected derivation length, including the correspondence over all admissible initial states in the universal case. The classical $\Sigma^0_2$- and $\Pi^0_3$-completeness results for positive almost-sure termination of probabilistic programs remain separate proof prerequisites.

## Sources

- Martin Avanzini, Georg Moser, Romain Péchoux and Simon Perdrix, "On the Hardness of Analyzing Quantum Programs Quantitatively", Programming Languages and Systems (ESOP 2024), Lecture Notes in Computer Science 14577, pp. 31–58, 2024, <https://doi.org/10.1007/978-3-031-57267-8_2>; read in arXiv:2312.13657v1, <https://arxiv.org/abs/2312.13657v1>: Sections 3.2–3.3 (the termination problems, and Theorem 1 with Table 1) and Theorem 6 in Appendix B, in the numbering of that version.
