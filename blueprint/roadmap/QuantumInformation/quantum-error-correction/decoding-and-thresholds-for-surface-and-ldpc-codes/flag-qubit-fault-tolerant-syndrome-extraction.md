# Flag-qubit fault-tolerant syndrome extraction

For a weight-$4$ stabilizer check on a distance-$3$ quantum code, pairing one syndrome ancilla with a single flag qubit (coupled by two CNOTs bracketing the interior data-ancilla gates) ensures every single-gate fault producing a data error of weight $\ge 2$ modulo the measured stabilizer triggers the flag. Turning this into fault-tolerant error correction with only two ancillas needs a code-specific recovery, which Chao and Reichardt give for the $[[5, 1, 3]]$ and $[[7, 1, 3]]$ codes and, with weight-$8$ checks and a specific gate order, for the $[[15, 7, 3]]$ Hamming code.

Let $\mathcal{C}$ be a distance-$3$ stabilizer code (such as the $[[7, 1, 3]]$ Steane or $[[5, 1, 3]]$ code), and consider measuring a weight-$4$ Pauli stabilizer generator $g = P_1 P_2 P_3 P_4$ (using controlled-$P_j$ gates from the syndrome ancilla in $|+\rangle$ and a flag ancilla in $|0\rangle$ measured in $Z$, specializing to CNOTs for CSS $X$-checks and dual bases for $Z$-checks) using one syndrome ancilla $a$ and one flag ancilla $f$. For an $X$-type stabilizer $g = X_1 X_2 X_3 X_4$, prepare $a$ in $|+\rangle$ (measured in $X$) and $f$ in $|0\rangle$ (measured in $Z$), with two CNOT gates $\mathrm{CNOT}_{a \to f}$ placed immediately after the first data gate and immediately before the fourth data gate; dually, for a $Z$-type stabilizer $Z_1 Z_2 Z_3 Z_4$, prepare $a$ in $|0\rangle$ (measured in $Z$) and $f$ in $|+\rangle$ (measured in $X$), with $\mathrm{CNOT}_{f \to a}$ bracketing the interior gates.

(Chao–Reichardt 2018, Sections II–IV and Figures 2–3)

**(1) Fault-free preservation.** In the absence of faults, the two flag CNOT gates cancel identically, the flag qubit returns deterministically to its trivial eigenstate ($+1$), and the syndrome qubit outputs the exact eigenvalue of $g$.

**(2) Hook-error flagging modulo $g$.** Every single-component circuit fault inside the syndrome-extraction gadget that propagates to a data error $E$ of weight $\ge 2$ *modulo the measured stabilizer $g$* (i.e., $\min(|E|, |E g|) \ge 2$, a hook error) flips the flag qubit to the $-1$ outcome. (A fault immediately after the first data gate propagates to $P_2 P_3 P_4 \equiv P_1 \pmod{g}$, which has weight $1$ modulo $g$ and does not require flagging.)

**(3) Code-specific recovery.** Detecting a hook error is not by itself enough: correcting it needs the possible flagged errors to be distinguishable, which depends on the code and on the order of the gates. For the $[[5, 1, 3]]$ code, the nontrivial data errors that a single fault triggering the flag can leave have distinct nontrivial syndromes (Figure 2(d)); the four syndromes are extracted in turn with flagged circuits, and whenever a flag is raised or a syndrome is nontrivial, all four are extracted again with unflagged circuits and the correction is chosen from a fixed list of flagged errors, or among errors of weight at most $1$. For the $[[7, 1, 3]]$ code, the flagged $Z$ components of a single-fault error on the check $IIIZZZZ$ are $1$, $Z_7$, $Z_6 Z_7$ and $Z_5 Z_6 Z_7 \sim Z_4$, distinguishable by their $X$ syndromes (Figure 3(b)). For the $[[15, 7, 3]]$ Hamming code the checks have weight $8$: the circuit of Figure 3(d) extracts the syndrome of $Z_{\{8, \dots, 15\}}$, its flagged errors are distinguishable by their $X$ syndromes, and the order of its CNOT gates matters; Claim 1 extends two-qubit extraction to every $[[2^r - 1, 2^r - 1 - 2r, 3]]$ Hamming code through a suitable permutation of the qubits in the circuit. In general the procedure works for a check equal, up to qubit permutations and local Clifford unitaries, to $Z_1 Z_2 \cdots Z_w$ when the errors $Q_j Z_{j+1} \cdots Z_w$, where $Q_j$ is one of $I$, $X$, $Y$, $Z$ on qubit $j$ and $2 \le j \le w - 1$, have distinct nontrivial syndromes; for a CSS code it is enough that these syndromes differ for $Q_j \in \{I, Z\}$.

## Depends on

- [Correctability criterion for stabilizer codes](../correctability-criterion-for-stabilizer-codes.md)
- [Distance of a stabilizer code](../distance-of-a-stabilizer-code.md)

## Proof depends on

- [Correctability criterion for stabilizer codes](../correctability-criterion-for-stabilizer-codes.md)
- [Distance of a stabilizer code](../distance-of-a-stabilizer-code.md)

## Sources

- R. Chao and B. W. Reichardt, *Quantum error correction with only two extra qubits*, Phys. Rev. Lett. 121 (2018), 050502, read as arXiv:1705.02329v1 (the only arXiv version): Section II (Figure 2 and the error-correction procedure for the $[[5, 1, 3]]$ code), Section III (Figure 3(b) for the $[[7, 1, 3]]$ code; Figure 3(d) and the gate-order remark for the $[[15, 7, 3]]$ code; Claim 1 for general Hamming codes) and Section IV (the general condition). <https://doi.org/10.1103/PhysRevLett.121.050502>
