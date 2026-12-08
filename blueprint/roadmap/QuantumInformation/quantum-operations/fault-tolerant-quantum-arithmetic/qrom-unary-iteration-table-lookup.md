# Quantum read-only memory (QROM) unary-iteration table lookup

For any classical table $T : \{0, \dots, L - 1\} \to \{0, 1\}^b$ ($L \ge 2$), the Babbush et al. QROM unary-iteration circuit computes $|x\rangle |y\rangle \mapsto |x\rangle |y \oplus T[x]\rangle$ using at most $L - 2$ logical-AND pairs ($4L - 8$ $T$-gates) uncontrolled, or $L - 1$ pairs ($4L - 4$ $T$-gates) with one external control.

Let $L \ge 2$ and $b \ge 1$ be integers, let $m = \lceil \log_2 L \rceil$, and let $T : \{0, \dots, L - 1\} \to \{0, 1\}^b$ be an arbitrary classical lookup table.

**(Theorem, Babbush et al. 2018, Section III.A).** Over Clifford+$T$ with intermediate Pauli measurements, there is an explicit *QROM unary-iteration* circuit on an $m$-qubit address register $|x\rangle$, a $b$-qubit target register $|y\rangle$, and at most $m$ clean ancilla qubits implementing

$$
\mathrm{QROM}_T : |x\rangle |y\rangle |0\rangle^{\otimes m} \longmapsto |x\rangle |y \oplus T[x]\rangle |0\rangle^{\otimes m} \qquad \text{for every } 0 \le x < L
$$

with non-Clifford cost:

- *Singly controlled lookup* (conditioned on an external control qubit $|c\rangle$): at most $L - 1$ temporary logical-AND compute–uncompute pairs ($4L - 4$ $T$-gates) and $m$ clean ancillas;
- *Uncontrolled lookup:* at most $L - 2$ temporary logical-AND pairs ($4L - 8$ $T$-gates, since the root branch requires no AND with an external control) and $m - 1$ clean ancillas,

together with at most $b L$ single-control CNOT gates (which incur $0$ $T$-gates).

## Proof sketch

Traverse the binary prefix tree over the $m$-bit address register $x = (x_{m-1}, \dots, x_0)$ in depth-first order from $x = 0$ to $x = L - 1$, storing at each depth $k \in \{1, \dots, m\}$ a single ancilla bit equal to the indicator that the top $k$ address bits match the current tree node (ANDed with $|c\rangle$ in the controlled case). Moving from a left child to its sibling right child flips the child indicator using a single CNOT from its parent ancilla (zero $T$-gates). In the controlled case, each of the $L - 1$ internal branching nodes of the pruned $L$-leaf binary tree (including the root, which ANDs $|c\rangle$ with $\neg x_{m-1}$) requires one temporary logical-AND computation on descent and one zero-$T$ measurement-based uncomputation on ascent, yielding $L - 1$ pairs ($4L - 4$ $T$-gates). In the uncontrolled case, the root indicator is simply $\neg x_{m-1}$ itself (requiring $0$ AND gates), saving $1$ pair to give at most $L - 2$ pairs ($4L - 8$ $T$-gates). At leaf $x$, single-control CNOTs from the depth-$m$ wire XOR $T[x]$ into $|y\rangle$.

## Depends on

- [Gidney temporary logical-AND gadget and zero-$T$ measurement uncomputation](gidney-temporary-logical-and-and-zero-t-uncomputation.md)

## Proof depends on

- [Gidney temporary logical-AND gadget and zero-$T$ measurement uncomputation](gidney-temporary-logical-and-and-zero-t-uncomputation.md)

## Sources

- R. Babbush, C. Gidney, D. W. Berry, N. Wiebe, J. McClean, A. Paler, A. Fowler and H. Neven, *Encoding Electronic Spectra in Quantum Circuits with Linear $T$ Complexity*, Phys. Rev. X 8 (2018), 041015, Section III.A. [https://doi.org/10.1103/PhysRevX.8.041015](https://doi.org/10.1103/PhysRevX.8.041015)
