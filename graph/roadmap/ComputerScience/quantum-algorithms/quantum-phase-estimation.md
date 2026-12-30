# Quantum phase estimation

Let $U$ be a unitary with an eigenvector $|u\rangle$, $U|u\rangle = e^{2\pi i\varphi}|u\rangle$ with
$\varphi \in [0,1)$, and suppose controlled-$U^{2^j}$ gates are available for $j = 0, \dots, n-1$. The
phase-estimation circuit on $n$ control qubits (Hadamard gates, the controlled powers of $U$, then the inverse
quantum Fourier transform and a measurement) outputs $b = 2^n\varphi$ with certainty when $2^n\varphi$ is an integer.
Otherwise, with probability at least $4/\pi^2$, it outputs an integer $b \in \{0, \dots, 2^n - 1\}$ such that
$b/2^n$ is a nearest $n$-bit approximation of $\varphi$ modulo $1$, that is, $b/2^n$ minimizes the distance to
$\varphi$ on the circle $\mathbb{R}/\mathbb{Z}$.

## Depends on

- [Quantum query algorithm](quantum-query-lower-bounds/query-algorithm.md)
- [Final state of a query algorithm](quantum-query-lower-bounds/final-amplitudes.md)
- [Probability of a measurement event](quantum-query-lower-bounds/output-prob.md)
- [The $n$-qubit Hadamard transform](deutsch-jozsa-and-bernstein-vazirani-algorithms/hadamard.md)
- [Coherent control of a unitary circuit](../../QuantumInformation/quantum-operations/finite-unitary-quantum-circuits/controlled.md)
- [Quantum Fourier transform matrix](../../QuantumInformation/quantum-operations/quantum-fourier-transform/qft-matrix.md)

## Proof depends on

- [The Hadamard transform is unitary](deutsch-jozsa-and-bernstein-vazirani-algorithms/hadamard-mem-unitary-group.md)
- [Block form of a controlled circuit](../../QuantumInformation/quantum-operations/finite-unitary-quantum-circuits/matrix-controlled-apply.md)
- [Quantum Fourier transform matrix](../../QuantumInformation/quantum-operations/quantum-fourier-transform/qft-matrix.md)
- [The quantum Fourier transform is unitary](../../QuantumInformation/quantum-operations/quantum-fourier-transform/qft-matrix-mem-unitary-group.md)
- [Phase-estimation coefficient](phase-estimation-coefficient-bound/pe-amp.md)
- [Coefficient at offset zero](phase-estimation-coefficient-bound/pe-amp-zero.md)
- [Squared-norm bound for the phase-estimation coefficient](phase-estimation-coefficient-bound/four-div-pi-sq-le-norm-sq-pe-amp.md)

## Sources

- R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6, §4.6. <https://arxiv.org/pdf/1907.09415v6>
- R. Cleve, A. Ekert, C. Macchiavello and M. Mosca, *Quantum algorithms revisited*, Proc. R. Soc. Lond. A 454 (1998) 339–354; arXiv:quant-ph/9708016, §5 (best $m$-bit approximation with probability at least $4/\pi^2$). <https://arxiv.org/abs/quant-ph/9708016>
