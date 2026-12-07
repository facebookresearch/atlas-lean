# Flag-qubit fault-tolerant syndrome extraction

For a weight-$4$ stabilizer check on a distance-$3$ quantum code, pairing one syndrome ancilla with a single flag qubit (coupled by two CNOTs bracketing the interior data-ancilla gates) ensures every single-gate fault producing a data error of weight $\ge 2$ modulo the measured stabilizer triggers the flag, enabling fault-tolerant extraction with only two ancillas.

Let $\mathcal{C}$ be a distance-$3$ stabilizer code (such as the $[[7, 1, 3]]$ Steane or $[[5, 1, 3]]$ code), and consider measuring a weight-$4$ Pauli stabilizer generator $g = P_1 P_2 P_3 P_4$ (using controlled-$P_j$ gates from the syndrome ancilla in $|+\rangle$ and a flag ancilla in $|0\rangle$ measured in $Z$, specializing to CNOTs for CSS $X$-checks and dual bases for $Z$-checks) using one syndrome ancilla $a$ and one flag ancilla $f$. For an $X$-type stabilizer $g = X_1 X_2 X_3 X_4$, prepare $a$ in $|+\rangle$ (measured in $X$) and $f$ in $|0\rangle$ (measured in $Z$), with two CNOT gates $\mathrm{CNOT}_{a \to f}$ placed immediately after the first data gate and immediately before the fourth data gate; dually, for a $Z$-type stabilizer $Z_1 Z_2 Z_3 Z_4$, prepare $a$ in $|0\rangle$ (measured in $Z$) and $f$ in $|+\rangle$ (measured in $X$), with $\mathrm{CNOT}_{f \to a}$ bracketing the interior gates.

(Chao–Reichardt 2018, equations (1)–(3) and Theorem 1)

**(1) Fault-free preservation.** In the absence of faults, the two flag CNOT gates cancel identically, the flag qubit returns deterministically to its trivial eigenstate ($+1$), and the syndrome qubit outputs the exact eigenvalue of $g$.

**(2) Hook-error flagging modulo $g$.** Every single-component circuit fault inside the syndrome-extraction gadget that propagates to a data error $E$ of weight $\ge 2$ *modulo the measured stabilizer $g$* (i.e., $\min(|E|, |E g|) \ge 2$, a hook error) flips the flag qubit to the $-1$ outcome. (A fault immediately after the first data gate propagates to $P_2 P_3 P_4 \equiv P_1 \pmod{g}$, which has weight $1$ modulo $g$ and does not require flagging.)

**(3) Adaptive fault-tolerant recovery.** Whenever the flag triggers, re-measuring the full stabilizer syndrome and applying a flag-conditioned lookup table maps every distinct single-fault hook error (up to stabilizers) to a unique syndrome or resolves it identically, satisfying the distance-$3$ fault-tolerance criterion for the $[[7, 1, 3]]$, $[[5, 1, 3]]$, and $[[15, 7, 3]]$ Hamming codes verified in Chao–Reichardt (2018) using only $2$ ancilla qubits per check.

## Proof sketch

In an $X$-stabilizer circuit, an $X$ fault on syndrome qubit $a$ occurring between the two flag CNOT gates (after data gate $2$) propagates forward onto data qubits $3$ and $4$ as the weight-$2$ hook error $X_3 X_4$ (which has weight $2$ modulo $X_1 X_2 X_3 X_4$) and simultaneously passes through the second $\mathrm{CNOT}_{a \to f}$, flipping flag qubit $f$ from $|0\rangle$ to $|1\rangle$. An $X$ fault occurring before the first flag CNOT passes through both flag CNOTs (leaving $f$ unflagged) and propagates to $X_1 X_2 X_3 X_4 = g \equiv I$, or after gate $1$ to $X_2 X_3 X_4 \equiv X_1 \pmod{g}$ (weight $1$ modulo $g$). A $Z$ fault on $a$ or $f$ causes at most a syndrome bit flip or weight-$1$ data error. Thus every unflagged single fault produces a data error of weight $\le 1$ modulo $g$, while every flagged single fault produces one of a small known set of hook errors resolvable by a subsequent unflagged syndrome round.

## Depends on

- [Correctability criterion for stabilizer codes](../correctability-criterion-for-stabilizer-codes.md)
- [Distance of a stabilizer code](../distance-of-a-stabilizer-code.md)

## Proof depends on

- [Correctability criterion for stabilizer codes](../correctability-criterion-for-stabilizer-codes.md)
- [Distance of a stabilizer code](../distance-of-a-stabilizer-code.md)

## Sources

- R. Chao and B. W. Reichardt, *Quantum error correction with only two extra qubits*, Phys. Rev. Lett. 121 (2018), 050502, equations (1)–(3) and Figures 1–2 (arXiv:1705.02329v2, Theorem 1). <https://doi.org/10.1103/PhysRevLett.121.050502>
