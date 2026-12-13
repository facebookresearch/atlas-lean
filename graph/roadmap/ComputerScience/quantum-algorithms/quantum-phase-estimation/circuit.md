# Phase-estimation circuit

Let $U$ be a unitary on a target register supplied in a normalized eigenstate $|u\rangle$, with $U|u\rangle=e^{2\pi i\varphi}|u\rangle$ and $0\le\varphi<1$. Let $N=2^n$, where $n$ is the number of control qubits. Given controlled-$U^{2^r}$ for each integer $0\le r<n$, the phase-estimation circuit is the following procedure:

1. Initialize the controls to $|0^n\rangle$ and apply a Hadamard gate to each control.
2. Apply $\Lambda_N(U)$: for a control basis state $|j\rangle$, leave the controls unchanged and apply $U^j$ to the target.
3. Apply $F_N^{-1}$ to the controls, where $F_N$ is the quantum Fourier transform with entries $N^{-1/2}e^{2\pi i ab/N}$ in row $a$ and column $b$, for $0\le a,b<N$.
4. Measure the controls in the computational basis. An outcome $B\in\{0,\ldots,N-1\}$ represents the estimate $B/N$ of $\varphi$.

## Depends on

- [The Hadamard transform on the control qubits](../deutsch-jozsa-and-bernstein-vazirani-algorithms/hadamard.md)
- [Controlled powers of a unitary](controlled-powers.md)
- [Quantum Fourier transform matrix](../../../QuantumInformation/quantum-operations/quantum-fourier-transform/qft-matrix.md)
- [Computational-basis measurement and the Born rule](../../../QuantumInformation/quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md)

## Proof depends on

None.

## Sources

- R. de Wolf, *Quantum Computing: Lecture Notes*, [arXiv:1907.09415v6](https://arxiv.org/abs/1907.09415v6), §4.5 (Fourier convention) and §4.6, steps 1–4 and Fig. 4.2.
- R. Cleve, A. Ekert, C. Macchiavello and M. Mosca, “Quantum algorithms revisited”, [arXiv:quant-ph/9708016v1](https://arxiv.org/abs/quant-ph/9708016v1), §5, controlled-power access and Fig. 6.
