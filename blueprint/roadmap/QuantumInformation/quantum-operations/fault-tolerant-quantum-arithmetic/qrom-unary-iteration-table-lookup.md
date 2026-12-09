# Quantum read-only memory (QROM) unary-iteration table lookup

For any classical table $T : \{0, \dots, L - 1\} \to \{0, 1\}^b$ ($L \ge 2$), the Babbush et al. QROM unary-iteration circuit computes $|x\rangle |y\rangle \mapsto |x\rangle |y \oplus T[x]\rangle$ with $T$-count $4L - 4$, independent of $b$.

Let $L \ge 2$ and $b \ge 1$ be integers, let $m = \lceil \log_2 L \rceil$, and let $T : \{0, \dots, L - 1\} \to \{0, 1\}^b$ be an arbitrary classical lookup table.

**(Theorem, Babbush et al. 2018, Sections III.A and III.C).** Over Clifford+$T$ with intermediate Pauli measurements, there is an explicit *QROM unary-iteration* circuit on an $m$-qubit address register $|x\rangle$, a $b$-qubit target register $|y\rangle$, and at most $m$ clean ancilla qubits implementing

$$
\mathrm{QROM}_T : |x\rangle |y\rangle |0\rangle^{\otimes m} \longmapsto |x\rangle |y \oplus T[x]\rangle |0\rangle^{\otimes m} \qquad \text{for every } 0 \le x < L
$$

with non-Clifford cost:

- *Singly controlled lookup* (conditioned on an external control qubit $|c\rangle$): at most $L - 1$ temporary logical-AND compute–uncompute pairs ($4L - 4$ $T$-gates) and $m$ clean ancillas;

together with at most $b L$ single-control CNOT gates (which incur $0$ $T$-gates).

## Depends on

- [Gidney temporary logical-AND gadget and zero-$T$ measurement uncomputation](gidney-temporary-logical-and-and-zero-t-uncomputation.md)

## Proof depends on

- [Gidney temporary logical-AND gadget and zero-$T$ measurement uncomputation](gidney-temporary-logical-and-and-zero-t-uncomputation.md)

## Sources

- R. Babbush, C. Gidney, D. W. Berry, N. Wiebe, J. McClean, A. Paler, A. Fowler and H. Neven, *Encoding Electronic Spectra in Quantum Circuits with Linear $T$ Complexity*, Phys. Rev. X 8 (2018), 041015, Section III.A. [https://doi.org/10.1103/PhysRevX.8.041015](https://doi.org/10.1103/PhysRevX.8.041015)
