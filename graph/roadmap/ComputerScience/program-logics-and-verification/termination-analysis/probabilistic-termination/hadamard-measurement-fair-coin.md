# A bounded Clifford+T command produces a fair bit from any initial state

Let $x$ be a Boolean destination, $b$ a distinct fresh Boolean scratch variable, and $q$ a qubit. Fix any finite ambient context containing these three variables. First measure $q$ in the computational basis into $b$, then apply $X$ to $q$ if $b$ is true and execute skip otherwise. Next apply $H$ to $q$ and measure $q$ in the computational basis into $x$. From every state well formed in the specified context, including one in which $q$ is entangled with other register qubits, this command terminates after at most five reduction steps. The final store has $x=0$ with probability $1/2$ and $x=1$ with probability $1/2$. Every classical variable other than $x$ and $b$ retains its initial value.

## Depends on

- [Reduction semantics of the Clifford+T while language](clifford-t-while-semantics.md)
- [Unitary evolution and elementary gates](../../../../QuantumInformation/quantum-foundations/unitary-evolution-and-elementary-gates.md)
- [Density matrices, pure states and reduced states](../../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)

## Proof depends on

None.

## Sources

- Martin Avanzini, Georg Moser, Romain Péchoux and Simon Perdrix, "On the Hardness of Analyzing Quantum Programs Quantitatively", ESOP 2024, doi:10.1007/978-3-031-57267-8_2, arXiv:2312.13657v1, Section 2, qubit initialization and Figure 4, pp. 8–9 for the operational rules; Appendix B.1, fair-coin construction, p. 31.
