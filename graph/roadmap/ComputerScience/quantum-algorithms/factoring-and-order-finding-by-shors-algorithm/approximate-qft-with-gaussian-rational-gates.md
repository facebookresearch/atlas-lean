# Approximate quantum Fourier transform with Gaussian-rational gates

There is an algorithm that, given a natural number $n$ and a rational $\varepsilon > 0$, outputs, in time polynomial in $n$ and the bit length of $\varepsilon$, a list of at most $n^2$ [encoded 2-local gates](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/qgate.md) with Gaussian-rational entries, all [well-formed](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/qgate-well-formed.md) on $\max(n, 2)$ qubits, with the following properties. Qubit $k$ is bit $k$ of the basis index, least significant first, $\lVert\cdot\rVert$ is the operator norm, and $A_q$ is the $q$-point [quantum Fourier transform matrix](../../../QuantumInformation/quantum-operations/quantum-fourier-transform/qft-matrix.md).

1. For $n \ge 2$, let $U$ be the [matrix of the list](../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/circuit-matrices-and-register-pair-layouts/circuit-matrix.md) on $n$ qubits, that is, the product of the matrices of its gates with the first gate rightmost. Then $\lVert U - e^{i n \pi/4} A_{2^n} \rVert \le \varepsilon$.
2. For $n = 1$, the list [implements](../../../QuantumInformation/quantum-operations/quantum-fourier-transform/implements-with-ancillas.md) $A_2$ exactly, up to the global phase $e^{i\pi/4}$, with one clean ancilla: qubit $0$ holds the data, qubit $1$ is a spectator that starts and ends in $|0\rangle$, and $v \otimes |0\rangle$ is mapped to $e^{i\pi/4} (A_2 v) \otimes |0\rangle$ for every $v \in \mathbb C^2$.
3. For $n = 0$, the list is empty.

## Expansion

A good expansion states on separate pages:

- for $k \ge 3$ and a rational $\delta > 0$, a Gaussian-rational number of modulus $1$ within $\delta$ of $e^{2\pi i/2^k}$, computed in time polynomial in $k$ and the bit length of $\delta$, and the resulting approximant of the controlled $R_k$ gate as a whole two-qubit gate, without a free phase;
- the output list, its length and its well-formedness;
- the error bound for $n \ge 2$ and the running time.

A further page may state that phase-shifted Hadamard gates prepare the uniform superposition exactly, up to a global phase. The approximation above does not use it.

## Depends on

- [Quantum Fourier transform matrix](../../../QuantumInformation/quantum-operations/quantum-fourier-transform/qft-matrix.md)
- [Encoded 2-local quantum gate](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/qgate.md)
- [Well-formed quantum gate](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/qgate-well-formed.md)
- [Matrix of a gate list](../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/circuit-matrices-and-register-pair-layouts/circuit-matrix.md)
- [Exact implementation with clean ancillas, up to a global phase](../../../QuantumInformation/quantum-operations/quantum-fourier-transform/implements-with-ancillas.md)
- [Polynomial-time computable functions](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/is-poly-time.md)

## Proof depends on

- [Exact circuit for the quantum Fourier transform](../../../QuantumInformation/quantum-operations/quantum-fourier-transform/qft-circuit-matrix-qft-gates.md)
- [Stage `p` of the QFT circuit](../../../QuantumInformation/quantum-operations/quantum-fourier-transform/qft-stage.md)
- [Qft Gates length le](../../../QuantumInformation/quantum-operations/quantum-fourier-transform/qft-gates-length-le.md)
- [The Hadamard gate is exact up to the global phase `e^{iπ/4}`](../../../QuantumInformation/quantum-operations/quantum-fourier-transform/gate-matrix-embedded-gate-omega-h.md)
- [The Hadamard gate with one clean ancilla as spectator](../../../QuantumInformation/quantum-operations/quantum-fourier-transform/implements-with-ancillas-embedded-gate-o.md)
- [The controlled `R_2` is exact](../../../QuantumInformation/quantum-operations/quantum-fourier-transform/gate-matrix-controlled-gate-s-gate.md)
- [Error budget for replacing unitary gates](shor-s-order-finding-algorithm/fourier-transforms-block-encodings-and-error-budgets/unitary-error-budgets/norm-circuit-sub-le.md)
- [Exactly unitary Gaussian-rational approximations of 1- and 2-qubit gates](../../../TheoryOfComputation/randomized-and-quantum-complexity/quantum-complexity-classes-and-hamiltonians/bounded-error-quantum-polynomial-time-bqp/exactly-unitary-gaussian-rational-approximations-of-1-and-2.md)
- [Polynomial-time generation of exactly unitary approximants of the Hadamard and phase gates](../../../TheoryOfComputation/randomized-and-quantum-complexity/quantum-complexity-classes-and-hamiltonians/bounded-error-quantum-polynomial-time-bqp/exact-gaussian-rational-quantum-gates/polynomial-time-generator-of-exactly-unitary-gate-approximants.md)
- [Circuit generators remain polynomial-time after replacing gates by exactly unitary approximants](../../../TheoryOfComputation/randomized-and-quantum-complexity/quantum-complexity-classes-and-hamiltonians/bounded-error-quantum-polynomial-time-bqp/circuit-generators-with-exactly-unitary-gate-approximants.md)

## Sources

- The main result is derived here.
- R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6, §4.5 (not read; unverified), for the exact circuit of Hadamard and controlled $R_s$ gates. <https://arxiv.org/pdf/1907.09415v6>
- P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms on a quantum computer*, arXiv:quant-ph/9508027v2 (SIAM J. Comput. 26 (1997)), Section 4 (not read; unverified), for the same circuit and its approximate form that leaves out small phases. <https://arxiv.org/abs/quant-ph/9508027>
