# Bias-tailored hypergraph-product and lifted-product quantum LDPC codes

Bias-tailored quantum LDPC codes apply a bipartite Hadamard Clifford deformation—generalizing the $XZZX$ surface code—to hypergraph-product or lifted-product CSS codes, preserving stabilizer check weight and encoding rate while aligning stabilizer syndromes with biased Pauli noise.

Let $H_1 \in \mathbb{F}_2^{m_1 \times n_1}$ and $H_2 \in \mathbb{F}_2^{m_2 \times n_2}$ be sparse classical parity-check matrices (or quasi-cyclic lifted matrices over a group ring $\mathbb{F}_2[G]$ for a finite abelian group $G$) with bounded row and column weights. Recall that the *hypergraph-product CSS code* $\operatorname{HGP}(H_1, H_2)$ has physical qubits partitioned into two blocks—the $(n_1 n_2)$-qubit block $Q_L$ (left) and the $(m_1 m_2)$-qubit block $Q_R$ (right)—and CSS check matrices

$$
H_X = \bigl(H_1 \otimes I_{n_2} \;\big|\; I_{m_1} \otimes H_2^T\bigr), \qquad H_Z = \bigl(I_{n_1} \otimes H_2 \;\big|\; H_1^T \otimes I_{m_2}\bigr).
$$

**(1) $XZZX$-type Clifford deformation of hypergraph-product codes.** (Roffe et al. 2023, Section 3) Applying a single-qubit Hadamard gate $H$ to every physical qubit in the right block $Q_R$ (while leaving the left block $Q_L$ untouched) yields the *bias-tailored hypergraph-product code* $\operatorname{HGP}_{XZ}(H_1, H_2)$, whose symplectic check matrix $(H_X' \mid H_Z')$ swaps the $X$ and $Z$ blocks on $Q_R$:

$$
H_X' = \begin{pmatrix} H_1 \otimes I_{n_2} & 0 \\ 0 & H_1^T \otimes I_{m_2} \end{pmatrix}, \qquad H_Z' = \begin{pmatrix} 0 & I_{m_1} \otimes H_2^T \\ I_{n_1} \otimes H_2 & 0 \end{pmatrix}.
$$

Each stabilizer generator thus acts as $X$ on one qubit block and $Z$ on the other, directly generalizing the unrotated $XZZX$ surface code (which is the special case where $H_1, H_2$ are classical repetition parity-check matrices).

**(2) Bias-tailored lifted-product codes.** Applying the identical blockwise Hadamard deformation on the second qubit block of a Panteleev–Kalachev lifted-product code $\operatorname{LP}(A, B)$ over $\mathbb{F}_2[\mathbb{Z}_\ell]$ preserves both the bounded stabilizer check weight and the encoding rate $k / n$ of the underlying lifted-product family, while tailoring the $Z$-error syndrome map to biased-noise BP+OSD decoding.

## Depends on

- [Clifford-deformed stabilizer codes](clifford-deformed-stabilizer-codes.md)
- [Quantum expander codes from hypergraph products of expander graphs](../decoding-and-thresholds-for-surface-and-ldpc-codes/quantum-expander-codes.md)

## Proof depends on

- [Clifford-deformed stabilizer codes](clifford-deformed-stabilizer-codes.md)
- [Quantum expander codes from hypergraph products of expander graphs](../decoding-and-thresholds-for-surface-and-ldpc-codes/quantum-expander-codes.md)

## Sources

- J. Roffe, L. Z. Cohen, A. O. Quintavalle, D. Chandra and E. T. Campbell, *Bias-tailored quantum LDPC codes*, Quantum 7 (2023), 1005, Sections 3–4. [https://doi.org/10.22331/q-2023-05-15-1005](https://doi.org/10.22331/q-2023-05-15-1005)
