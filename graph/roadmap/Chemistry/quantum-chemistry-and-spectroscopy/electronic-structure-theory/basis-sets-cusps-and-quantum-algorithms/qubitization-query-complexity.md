# Low-Chuang Qubitization Query Complexity

Given a block encoding of $H/\alpha$, for instance from a linear combination of unitaries with 1-norm $\alpha$, qubitization implements $e^{-iHt}$ to accuracy $\varepsilon$ with $O(\alpha|t|+\log(1/\varepsilon))$ queries, so simulation cost scales with the 1-norm of the Hamiltonian representation.

Let $H$ be a Hermitian operator on an $n$-qubit system and $\alpha\ge\|H\|$. A block encoding of $H/\alpha$ is a unitary $U$ on $\mathbb{C}^{2^a}\otimes\mathbb{C}^{2^n}$ together with an ancilla state $|G\rangle\in\mathbb{C}^{2^a}$ such that

$$
(\langle G|\otimes I)\,U\,(|G\rangle\otimes I)=\frac{H}{\alpha}.
$$

For example, if $H=\sum_{j=1}^{M}\alpha_jU_j$ with $\alpha_j>0$ and unitaries $U_j$ (such as Pauli strings), then $\alpha=\sum_j\alpha_j$, $|G\rangle=\sum_j\sqrt{\alpha_j/\alpha}\,|j\rangle$ and $U=\sum_j|j\rangle\langle j|\otimes U_j$ form a block encoding. Then for every real $t$ and $\varepsilon\in(0,1)$ there is a quantum circuit $V$ on $O(1)$ additional qubits plus the ancilla register, and an ancilla state $|G'\rangle$, such that

$$
\bigl\|(\langle G'|\otimes I)\,V\,(|G'\rangle\otimes I)-e^{-iHt}\bigr\|\le\varepsilon ,
$$

where $V$ uses $O\bigl(\alpha|t|+\log(1/\varepsilon)\bigr)$ applications of controlled-$U$ and controlled-$U^{\dagger}$, plus $O(a)$ additional elementary gates per application and the preparation of $|G\rangle$. The bound is additive in $\alpha|t|$ and $\log(1/\varepsilon)$; the linear dependence on $\alpha|t|$ cannot be improved in general by the no-fast-forwarding theorem.

## Context

For electronic-structure Hamiltonians written as sums of Pauli or tensor terms, this theorem makes the 1-norm $\alpha$ the key cost parameter of phase estimation and time evolution, driving research on low-norm factorizations of the two-electron integrals.

## Depends on

None.

## Proof depends on

None.

## Expansion

The qubitization construction combines $U$ with a reflection about $|G\rangle$ into a walk operator whose action decomposes into two-dimensional invariant subspaces, one per eigenvalue $\lambda$ of $H$, on which it acts as a rotation by $\pm\arccos(\lambda/\alpha)$. Quantum signal processing then implements polynomial transformations of these rotations, and the Jacobi-Anger expansion of $e^{-i\alpha t\cos\theta}$, truncated at degree $O(\alpha|t|+\log(1/\varepsilon))$, approximates $e^{-iHt}$ on every subspace; a linear-combination step recombines the real and imaginary parts. Prerequisites are the invariant-subspace lemma for the walk operator, the existence theorem for quantum signal processing phase sequences realizing bounded polynomials of definite parity, and truncation bounds for Bessel-function expansions.

## Sources

- G. H. Low and I. L. Chuang, Hamiltonian simulation by qubitization, Quantum 3 (2019) 163. [doi:10.22331/q-2019-07-12-163](https://doi.org/10.22331/q-2019-07-12-163)
