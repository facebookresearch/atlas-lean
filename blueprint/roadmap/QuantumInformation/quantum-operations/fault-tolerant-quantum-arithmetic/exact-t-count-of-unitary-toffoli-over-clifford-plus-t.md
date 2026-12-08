# Exact $T$-count and $T$-depth bounds for Toffoli over Clifford+$T$

Over the Clifford+$T$ gate set, every exact ancilla-free unitary circuit implementing the three-qubit Toffoli ($\mathrm{CCX}$) gate requires at least $7$ $T$-gates (with $7$ achieved at $T$-depth $3$ ancilla-free or $T$-depth $1$ using $4$ clean ancillas), while relative-phase or measurement-assisted Toffoli suffices with $4$ $T$-gates.

Consider three-qubit circuits over the universal gate set $\mathcal{G}_{\mathrm{Cl}+T} = \{H, S, \mathrm{CNOT}, T\}$ where $T = \operatorname{diag}(1, e^{i\pi/4})$ and $T^\dagger = T^7$ each contribute $1$ to the *$T$-count*.

**(Theorem, Selinger 2013; Amy et al. 2013; Gosset et al. 2014; Jones 2013).**

**(1) Exact ancilla-free unitary $T$-count.** Up to global phase, the unitary Toffoli gate $\mathrm{CCX}|a, b, c\rangle = |a, b, c \oplus ab\rangle$ (equivalently $\mathrm{CCZ} = (I \otimes I \otimes H)\,\mathrm{CCX}\,(I \otimes I \otimes H)$) obeys the phase-polynomial identity

$$
\mathrm{CCZ} = \operatorname{diag}\bigl(e^{i\frac{\pi}{4}(a + b + c - (a \oplus b) - (a \oplus c) - (b \oplus c) + (a \oplus b \oplus c))}\bigr) \qquad (a, b, c \in \{0, 1\}),
$$

and satisfies matching upper and lower bounds:

- *Upper bound:* $\mathrm{CCZ}$ (and $\mathrm{CCX}$) decomposes exactly into $7$ $T$/$T^\dagger$ gates and $6$ CNOTs at $T$-depth $3$ with $0$ ancillas, or $T$-count $7$ and $T$-depth $1$ using $4$ clean ancillas (Selinger 2013, Section III).
- *Matching lower bound:* No ancilla-free unitary Clifford+$T$ circuit with $T$-count $\le 6$ implements $\mathrm{CCX}$ (or $\mathrm{CCZ}$) up to global phase (Gosset–Kliuchnikov–Mosca–Russo 2014, Theorem 1; Amy et al. 2013).

**(2) Reduction to $4$ $T$-gates with measurement and $1$ ancilla.** Allowing one clean ancilla qubit, intermediate computational-basis measurement, and classically controlled Clifford corrections reduces the exact $\mathrm{CCX}$ (or $\mathrm{CCZ}$) $T$-count from $7$ to $4$ (Jones 2013, Phys. Rev. A 87, 022328, Section II).

## Proof sketch

For the $7$-gate identity, verify for every $(a, b, c) \in \{0, 1\}^3$ that the integer expression $a + b + c - (a \oplus b) - (a \oplus c) - (b \oplus c) + (a \oplus b \oplus c)$ equals $4 a b c$ (it vanishes whenever any bit is $0$, and equals $1 + 1 + 1 - 0 - 0 - 0 + 1 = 4$ when $a = b = c = 1$), so $e^{i(\pi/4)\cdot 4abc} = (-1)^{abc}$. Each of the $7$ parity terms requires one $T$ or $T^\dagger$ gate, and computing the $4$ non-singleton parities onto $4$ clean ancillas in parallel executes all $7$ $T$-gates simultaneously in $T$-depth $1$. Optimality of $7$ ancilla-free follows from channel-representation smallest-denominator-exponent analysis over $\mathbb{Z}[\frac{1}{\sqrt{2}}, i]$ (Gosset et al. 2014).

## Depends on

- [Clifford plus $T$ is universal](../../quantum-error-correction/universal-gate-sets/clifford-plus-t-is-universal.md)
- [Conjugation of Pauli operators by $H$, $S$ and CNOT](../../quantum-error-correction/clifford-group/conjugation-of-pauli-operators-by-h-s-and-cnot.md)

## Proof depends on

- [Clifford plus $T$ is universal](../../quantum-error-correction/universal-gate-sets/clifford-plus-t-is-universal.md)
- [Stabilizer rank and classical simulation of Clifford + T circuits](../../quantum-error-correction/decoding-and-thresholds-for-surface-and-ldpc-codes/stabilizer-rank-and-magic-state-simulation-bounds.md)

## Sources

- P. Selinger, *Quantum circuits of $T$-depth one*, Phys. Rev. A 87 (2013), 042302, Section III. [https://doi.org/10.1103/PhysRevA.87.042302](https://doi.org/10.1103/PhysRevA.87.042302)
- M. Amy, D. Maslov, M. Mosca and M. Roetteler, *A Meet-in-the-Middle Algorithm for Fast Synthesis of Depth-Optimal Quantum Circuits*, IEEE Trans. Comput.-Aided Des. Integr. Circuits Syst. 32 (2013), 818–830. [https://doi.org/10.1109/TCAD.2013.2244643](https://doi.org/10.1109/TCAD.2013.2244643)
- D. Gosset, V. Kliuchnikov, M. Mosca and V. Russo, *An algorithm for the $T$-count*, Quantum Inf. Comput. 14 (2014), 1261–1276. [https://doi.org/10.26421/QIC14.15-16-1](https://doi.org/10.26421/QIC14.15-16-1)
- C. Jones, *Low-overhead constructions for the fault-tolerant Toffoli gate*, Phys. Rev. A 87 (2013), 022328, Section II. [https://doi.org/10.1103/PhysRevA.87.022328](https://doi.org/10.1103/PhysRevA.87.022328)
