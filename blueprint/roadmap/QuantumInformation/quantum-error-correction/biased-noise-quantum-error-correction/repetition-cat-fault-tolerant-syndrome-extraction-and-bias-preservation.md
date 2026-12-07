# Fault-tolerant bias-preserving syndrome extraction in repetition-cat codes

Measuring the $X_j X_{j+1}$ checks of a distance-$d$ repetition-cat code using ancilla cat qubits prepared in $|+_L\rangle$, bias-preserving $\mathrm{CNOT}$ gates controlled by the ancilla, and $X$-basis parity readout preserves noise bias through the entire circuit and achieves a circuit-level phase-flip threshold with $2d - 1$ modes.

Consider a distance-$d$ ($d \ge 3$ odd) phase-flip repetition code $\mathcal{R}_d^Z$ on $d$ data cat qubits paired with $d - 1$ ancilla cat qubits, one per stabilizer $S_j = X_j X_{j+1}$ ($1 \le j \le d - 1$).

**(Theorem, Guillaud–Mirrahimi 2019, Section IV; Guillaud–Mirrahimi 2021).** Each round of syndrome extraction executes: (i) prepare each ancilla $a_j$ in $|+_L\rangle$; (ii) apply two bias-preserving $\mathrm{CNOT}$ gates $\mathrm{CNOT}_{a_j \to j}$ and $\mathrm{CNOT}_{a_j \to j+1}$ controlled on ancilla $a_j$ and targeting data qubits $j$ and $j + 1$; (iii) measure each ancilla $a_j$ in the $X$-basis.

**(1) Exact stabilizer measurement and zero $Z$-hook error propagation.** Conjugating $X_{a_j}$ by $\mathrm{CNOT}_{a_j \to j+1}\mathrm{CNOT}_{a_j \to j}$ gives $X_{a_j} X_j X_{j+1}$, so measuring $X_{a_j}$ projects onto the $S_j = X_j X_{j+1}$ eigenspace. Moreover, because $\mathrm{CNOT}_{a_j \to j}$ maps $Z_{a_j} \mapsto Z_{a_j}$ and $Z_j \mapsto Z_{a_j} Z_j$, a phase-flip error $Z_{a_j}$ on the ancilla *never* propagates onto data qubits (it only flips the classical syndrome bit $m_j$), whereas a data phase-flip $Z_j$ propagates solely to $Z_{a_j}$ (detection) without inducing $X$-errors on any qubit.

**(2) Circuit-level phase-flip threshold and $O(d)$ space-time decoding.** Repeating the syndrome extraction for $d$ rounds under a bias-preserving circuit-level local stochastic noise model with $Z$-fault rate $p_Z$ per location and bit-flip rate $p_X \ll p_Z$ maps $Z$-fault detection onto a $2\mathrm{D}$ $(d \times d)$ space-time matching graph (identical to the 2D Ising/toric matching strip). Below a positive circuit-level phase-flip threshold $p_{\mathrm{th}, Z}^{\mathrm{circ}} > 0$, 2D space-time minimum-weight perfect matching suppresses the logical $Z$-error rate exponentially as $O((p_Z / p_{\mathrm{th}, Z}^{\mathrm{circ}})^{(d+1)/2})$, while the logical $X$-error rate scales as $O(d^2 p_X)$ across $d$ rounds.

## Proof sketch

Using the Pauli conjugation identities $\mathrm{CNOT}_{c \to t}(X_c \otimes I_t)\mathrm{CNOT}_{c \to t} = X_c \otimes X_t$, $\mathrm{CNOT}_{c \to t}(Z_c \otimes I_t)\mathrm{CNOT}_{c \to t} = Z_c \otimes I_t$, and $\mathrm{CNOT}_{c \to t}(I_c \otimes Z_t)\mathrm{CNOT}_{c \to t} = Z_c \otimes Z_t$: ancilla initialization in $|+_L\rangle$ satisfies $X_{a_j}|+_L\rangle = |+_L\rangle$, so after both CNOTs the joint state satisfies $X_{a_j} X_j X_{j+1} |\Psi\rangle = |\Psi\rangle$. Any single ancilla $Z_{a_j}$ fault commutes with both CNOTs and flips only the $X_{a_j}$ measurement outcome (a timelike edge in the 2D space-time matching graph), while a data $Z_j$ fault between rounds flips adjacent checks $S_{j-1}, S_j$ (a spacelike edge). Thus every single $Z$-fault creates at most two space-time defects, establishing a percolation/MWPM threshold $p_{\mathrm{th}, Z}^{\mathrm{circ}} > 0$.

## Depends on

- [Logical error rate, bit-flip floor, and optimal distance of the repetition-cat code](logical-error-rate-and-bit-flip-floor-of-repetition-cat-code.md)
- [Fault-tolerant gate gadget](../fault-tolerance-and-threshold/fault-tolerant-gate-gadget.md)
- [Flag-qubit fault-tolerant syndrome extraction](../decoding-and-thresholds-for-surface-and-ldpc-codes/flag-qubit-fault-tolerant-syndrome-extraction.md)

## Proof depends on

- [Logical error rate, bit-flip floor, and optimal distance of the repetition-cat code](logical-error-rate-and-bit-flip-floor-of-repetition-cat-code.md)
- [Local stochastic error model](../fault-tolerance-and-threshold/local-stochastic-error-model.md)

## Sources

- J. Guillaud and M. Mirrahimi, *Repetition cat qubits for fault-tolerant quantum computation*, Phys. Rev. X 9 (2019), 041053, Section IV. [https://doi.org/10.1103/PhysRevX.9.041053](https://doi.org/10.1103/PhysRevX.9.041053)
- J. Guillaud and M. Mirrahimi, *Error rates and resource overheads of repetition cat qubits*, Phys. Rev. A 103 (2021), 042413, Section IV. [https://doi.org/10.1103/PhysRevA.103.042413](https://doi.org/10.1103/PhysRevA.103.042413)
