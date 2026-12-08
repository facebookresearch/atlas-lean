# Gidney temporary logical-AND gadget and zero-$T$ measurement uncomputation

Computing a logical AND into a clean ancilla $|a, b, 0\rangle \mapsto |a, b, a \wedge b\rangle$ via $4$ $T$-gates and later uncomputing $|a, b, a \wedge b\rangle \mapsto |a, b, 0\rangle$ by $X$-basis measurement and a classically controlled $\mathrm{CZ}$ fixup costs only $4$ $T$-gates total per compute–uncompute pair (zero $T$-gates for uncomputation).

Let $|\psi\rangle = \sum_{a, b \in \{0, 1\}} \alpha_{ab} |a, b\rangle$ be an arbitrary two-qubit quantum state (possibly entangled with external registers) paired with a clean ancilla qubit initialized in $|0\rangle$.

**(Theorem, Gidney 2018, Section 2; Jones 2013).**

**(1) $4$-$T$ computation into a clean ancilla.** Preparing the ancilla in $|T\rangle = T|+\rangle$ (consuming $1$ $T$-gate) and applying a Clifford circuit together with $3$ additional $T$/$T^\dagger$ gates ($4$ $T$-gates in total, in $T$-depth $2$, with $0$ intermediate measurements) implements the exact logical-AND isometry

$$
\mathrm{AND}_{\mathrm{comp}} : \sum_{a, b} \alpha_{ab} |a, b\rangle |0\rangle \longmapsto \sum_{a, b} \alpha_{ab} |a, b\rangle |a \wedge b\rangle.
$$

(Alternatively, consuming a single pre-distilled $|\mathrm{CCZ}\rangle$ magic state via gate teleportation achieves the same logical-AND computation in a single teleportation step; Gidney 2018, Section 2.)

**(2) Zero-$T$ measurement-based uncomputation.** Given any state of the form $|\Phi\rangle = \sum_{a, b \in \{0, 1\}} \alpha_{ab} |a, b\rangle |a \wedge b\rangle$, applying $H$ to the third qubit, measuring it in the computational basis to obtain outcome $m \in \{0, 1\}$, and applying the Clifford gate $\mathrm{CZ}_{1, 2}^m$ on qubits $(1, 2)$ deterministically restores the exact unentangled state $\sum_{a, b} \alpha_{ab} |a, b\rangle$ (with the ancilla reset to $|0\rangle$) using $0$ $T$-gates.

Consequently, every paired Toffoli compute–uncompute cycle on a clean temporary ancilla costs $4$ $T$-gates in total instead of $14$ (two $7$-$T$ unitary Toffolis) or $8$ (two $4$-$T$ relative-phase Toffolis).

## Proof sketch

Applying $H$ to the third qubit of $|\Phi\rangle = \sum_{a, b} \alpha_{ab} |a, b\rangle |a \wedge b\rangle$ yields

$$
(I \otimes I \otimes H)|\Phi\rangle = \frac{1}{\sqrt{2}} \sum_{a, b} \alpha_{ab} |a, b\rangle |0\rangle + \frac{1}{\sqrt{2}} \sum_{a, b} (-1)^{a \wedge b}\, \alpha_{ab} |a, b\rangle |1\rangle.
$$

Each measurement outcome $m \in \{0, 1\}$ occurs with probability $1/2$: if $m = 0$, the post-measurement state on the first two qubits is already $\sum_{a, b} \alpha_{ab} |a, b\rangle$; if $m = 1$, it is $\sum_{a, b} (-1)^{ab} \alpha_{ab} |a, b\rangle = \mathrm{CZ}_{1,2} \sum_{a, b} \alpha_{ab} |a, b\rangle$, so applying the self-inverse Clifford gate $\mathrm{CZ}_{1,2}$ recovers $\sum_{a, b} \alpha_{ab} |a, b\rangle$ identically with zero $T$-gates.

## Depends on

- [Exact $T$-count and $T$-depth bounds for Toffoli over Clifford+$T$](exact-t-count-of-unitary-toffoli-over-clifford-plus-t.md)
- [Gate teleportation](../../quantum-error-correction/fault-tolerant-gates/gate-teleportation.md)

## Proof depends on

- [Exact $T$-count and $T$-depth bounds for Toffoli over Clifford+$T$](exact-t-count-of-unitary-toffoli-over-clifford-plus-t.md)
- [Gate teleportation](../../quantum-error-correction/fault-tolerant-gates/gate-teleportation.md)

## Sources

- C. Gidney, *Halving the cost of quantum addition*, Quantum 2 (2018), 74, Section 2. [https://doi.org/10.22331/q-2018-06-18-74](https://doi.org/10.22331/q-2018-06-18-74)
- C. Jones, *Low-overhead constructions for the fault-tolerant Toffoli gate*, Phys. Rev. A 87 (2013), 022328. [https://doi.org/10.1103/PhysRevA.87.022328](https://doi.org/10.1103/PhysRevA.87.022328)
