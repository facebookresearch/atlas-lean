# Stabilizer-nullity lower bound on non-Clifford $T$-count

For any $n$-qubit pure state $|\psi\rangle$, its stabilizer nullity $\nu(|\psi\rangle) = n - \log_2 |\mathcal{S}(|\psi\rangle)|$ is non-increasing under Cliffords and Pauli measurements and grows by at most $1$ per $T$-gate, yielding the exact lower bound $t \ge \nu(U|\phi\rangle)$ for any adaptive Clifford+$T$ circuit acting on a stabilizer state $|\phi\rangle$.

For an $n$-qubit pure state $|\psi\rangle \in (\mathbb{C}^2)^{\otimes n}$ ($n \ge 1$), let $\mathcal{S}(|\psi\rangle) = \{P \in \mathcal{P}_n / \{\pm 1, \pm i\} : \exists s \in \{\pm 1\},\; s P |\psi\rangle = |\psi\rangle\}$ denote its unsigned Pauli stabilizer subgroup (a subgroup of $\mathbb{F}_2^{2n}$ of size $2^k$ for some $0 \le k \le n$), and define its *stabilizer nullity*

$$
\nu(|\psi\rangle) := n - \log_2 |\mathcal{S}(|\psi\rangle)| \in \{0, 1, \dots, n\}.
$$

**(Theorem, Beverland–Campbell–Howard–Kliuchnikov 2020, Section 4).**

**(1) Monotonicity and additivity under adaptive Clifford+$T$ circuits.** The stabilizer nullity satisfies:

- $\nu(|\phi\rangle) = 0$ if and only if $|\phi\rangle$ is a stabilizer state;
- $\nu(C|\psi\rangle) = \nu(|\psi\rangle)$ for every Clifford unitary $C$;
- $\nu$ is non-increasing under every single- or multi-qubit Pauli measurement (for every post-measurement outcome of nonzero probability);
- $\nu(|\psi_1\rangle \otimes |\psi_2\rangle) = \nu(|\psi_1\rangle) + \nu(|\psi_2\rangle)$;
- applying a single $T$-gate (or magic-state injection of one $|T\rangle$ state, which has $\nu(|T\rangle) = 1$) increases $\nu$ by at most $1$: $\nu(T_j |\psi\rangle) \le \nu(|\psi\rangle) + 1$.

**(2) Lower bound on $T$-count of arithmetic and multi-controlled unitaries.** If an adaptive circuit of Clifford unitaries, ancilla stabilizer states, Pauli measurements, classically controlled Cliffords, and $t$ single-qubit $T$-gates implements a unitary $U$ (leaving ancillas in an unentangled product state $|\chi_{\mathrm{anc}}\rangle$), then for every $n$-qubit stabilizer input state $|\phi\rangle$,

$$
t \ge \nu\bigl(U |\phi\rangle\bigr).
$$

In particular, for the $m$-fold parallel $\mathrm{CCZ}^{\otimes m}$ state $|\mathrm{CCZ}\rangle^{\otimes m} = \mathrm{CCZ}^{\otimes m}|+\rangle^{\otimes 3m}$, we have $\nu(|\mathrm{CCZ}\rangle) = 3$, giving $t \ge 3m$, and applying the bound to reversible arithmetic circuits such as the $n$-bit adder yields linear-in-$n$ lower bounds on $T$-count even with arbitrary ancillas and adaptive measurements (Beverland et al. 2020, Sections 4–5).

## Depends on

- [Exact $T$-count and $T$-depth bounds for Toffoli over Clifford+$T$](exact-t-count-of-unitary-toffoli-over-clifford-plus-t.md)
- [Subset products of the generators](../../quantum-error-correction/stabilizer-codes/stabilizer-group.md)
- [Stabilizer rank and classical simulation of Clifford + T circuits](../../quantum-error-correction/decoding-and-thresholds-for-surface-and-ldpc-codes/stabilizer-rank-and-magic-state-simulation-bounds.md)

## Proof depends on

- [Subset products of the generators](../../quantum-error-correction/stabilizer-codes/stabilizer-group.md)
- [Conjugation of Pauli operators by $H$, $S$ and CNOT](../../quantum-error-correction/clifford-group/conjugation-of-pauli-operators-by-h-s-and-cnot.md)

## Sources

- M. Beverland, E. Campbell, M. Howard and V. Kliuchnikov, *Lower bounds on the non-Clifford resources for quantum computations*, Quantum Sci. Technol. 5 (2020), 035009, Sections 4–5. [https://doi.org/10.1088/2058-9565/ab8963](https://doi.org/10.1088/2058-9565/ab8963)
