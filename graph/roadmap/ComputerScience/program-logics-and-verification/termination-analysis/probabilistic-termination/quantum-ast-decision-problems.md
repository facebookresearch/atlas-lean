# Almost-sure termination problems for quantum while programs

A program $C$ has Boolean, natural-number and qubit variables. Natural numbers range over $\mathbb N=\{0,1,2,\ldots\}$. Natural expressions use variables, constants, addition, subtraction truncated at zero (the difference of $a$ and $b$ is $\max(0,a-b)$) and multiplication. Boolean expressions use variables, false, true, equality and strict less-than on naturals, negation, conjunction and disjunction.

Commands are skip, typed classical assignment, sequencing, if-then-else, while, gate application and measurement into a Boolean. A gate acts on an ordered tuple of distinct qubits of its arity. The gate names are $I,X,Y,Z,H,S,\mathrm{CNOT},T$ (identity, the three Pauli gates, Hadamard, phase, controlled NOT and the $\pi/4$ phase gate). The Clifford+T unitaries are given by finite sequential and tensor compositions of $H,S,\mathrm{CNOT},T$, with $S=\operatorname{diag}(1,i)$ and $T=\operatorname{diag}(1,e^{i\pi/4})$.

A state $\sigma=(s,\rho)$ consists of a store $s$ giving each Boolean variable a bit ($0$ for false, $1$ for true) and each natural variable a value in $\mathbb N$, and a density matrix $\rho$ on the ordered register of $m$ qubits. The matrix is positive semidefinite of trace one and size $2^m$, with complex algebraic entries. For $m=0$ it is the matrix $(1)$. Take the variables occurring in $C$ as the initial context. This context stays fixed during reduction; a well-formed configuration pairs a residual command using only those variables, or the terminal symbol $\downarrow$, with a state on the whole context.

Start with unit mass at $(C,\sigma)$. In each round retain terminal configurations and advance every other branch one step, multiplying branch probabilities and summing coincident masses. Skip, assignment, gate application and measurement finish in one step. An assignment stores the value of its expression. A sequence steps the first command and passes to the second as soon as the first finishes. A conditional selects its branch in one step. A loop exits on a false test and otherwise unfolds to the body followed by the loop.

A gate extended by the identity to the other qubits sends $\rho$ to $U\rho U^*$, where $U$ denotes the extended unitary. For computational-basis measurement, let $P_b$ project onto basis strings having bit $b\in\{0,1\}$ at the measured position. With probability $p_b=\operatorname{tr}(P_b\rho)$, store $b$ and replace $\rho$ by $P_b\rho P_b/p_b$ if $p_b>0$; when $p_b=0$ the stipulated state is $I/2^m$ and the branch carries no mass.

Write $t_n(C,\sigma)$ for the terminal mass after $n$ rounds, including $n=0$. The terminal subdistribution assigns each final state its limiting mass. **AST** takes a program and a well-formed state and asks whether the total mass of this subdistribution is one. **UAST** takes the program alone and asks for AST from every well-formed state, including every admissible mixed state.

**Input convention.** Use natural-number codes in binary, with natural constants and bits coded by their values. Index variables separately by type and order each type by index. Use lists for tuples: $0$ encodes the empty list and $1+\langle h,t\rangle$ a head $h$ followed by a tail of code $t$, using the linked pairing function. A variable reference is a pair of type tag and index. Encode syntax trees as lists starting with a constructor tag (numbered from zero within each category in the orders above), followed by argument codes in syntax order. For assignments and measurements put the destination first; for gate applications put the target list before the gate. Gate trees allow sequential and tensor composition after the listed gate names. Encode an AST input as the list of program, Boolean values, natural values and row-major matrix entries, with each group of values a list in variable or lexicographic basis order. A UAST input is the program tree itself.

An algebraic entry has code $(f,a,b,r)$: its primitive integer minimal polynomial $f$ with positive leading coefficient, given as a list of coefficients in ascending order, and an open disc of centre $a+bi$ and radius $r>0$ containing just that root, with $a,b,r$ rational. Use reduced numerator-denominator pairs with positive denominator, and encode signed integers $k$ and $-k-1$ by $2k$ and $2k+1$ respectively for $k\ge0$. Reject malformed codes, including ill-typed commands and invalid states.

## Depends on

- [Unitary evolution and elementary gates](../../../../QuantumInformation/quantum-foundations/unitary-evolution-and-elementary-gates.md)
- [Density matrices, pure states and reduced states](../../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Positive-operator-valued measurements and the Born rule](../../../../QuantumInformation/quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md)
- [The pairing function is computable](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/computable-pair.md)

## Proof depends on

None.

## Sources

- Martin Avanzini, Georg Moser, Romain Péchoux and Simon Perdrix, *On the Hardness of Analyzing Quantum Programs Quantitatively*, [ESOP 2024, LNCS 14577](https://doi.org/10.1007/978-3-031-57267-8_2), §2, Figs. 2 and 4 and pp. 34–40, for the language, states and reduction; §3, pp. 42–44, for the gate restriction, exact algebraic data (the authors use Cohn's representation) and Definitions 5 and 6. The list and tag conventions specify the input format here.
- Martin Avanzini, Georg Moser, Romain Péchoux and Simon Perdrix, *On the Hardness of Analyzing Quantum Programs Quantitatively*, [arXiv:2312.13657v1](https://arxiv.org/pdf/2312.13657v1) (2023), §2 and §§3.1–3.2, especially pp. 9 and 12–14, for the same conventions.
- Brett Giles and Peter Selinger, *Exact synthesis of multiqubit Clifford+T circuits*, [arXiv:1212.0506v3](https://arxiv.org/pdf/1212.0506v3) (2013), §1, (1), for the unitary phase gate $S$ and the matrices of $H$, $T$ and controlled NOT. Physical Review A 87, 032332 (2013) (not read; unverified).
- Joël Ouaknine and James Worrell, *Positivity Problems for Low-Order Linear Recurrence Sequences*, [arXiv:1307.2779v2](https://arxiv.org/pdf/1307.2779v2) (2013), §3, PDF p. 4, around (3.2), for the polynomial and isolating disc representation and exact arithmetic. [SODA proceedings edition](https://doi.org/10.1137/1.9781611973402.27) (not read; unverified).
