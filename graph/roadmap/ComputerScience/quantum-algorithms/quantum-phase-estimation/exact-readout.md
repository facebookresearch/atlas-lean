# Exact readout of a binary eigenphase

Let $U$ be unitary and let $|u\rangle$ be a normalized eigenstate with eigenvalue $e^{2\pi i\varphi}$, where $0\le\varphi<1$. Run the phase-estimation circuit on this eigenstate with $n$ control qubits and the controlled gates for $U^{2^r}$, $0\le r<n$. Write $N=2^n$. If $a=N\varphi$ is an integer, measuring the controls after the inverse Fourier transform returns $a$ with probability one.

## Depends on

- [Phase-estimation circuit](circuit.md)

## Proof depends on

- [Control register after the controlled powers](control-register-state.md)
- [Fourier transform of a computational basis state](../../../QuantumInformation/quantum-operations/quantum-fourier-transform/qft-matrix.md)
- [Unitarity of the quantum Fourier transform](../../../QuantumInformation/quantum-operations/quantum-fourier-transform/qft-matrix-mem-unitary-group.md)
- [Born weight of a basis outcome](../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/finite-state/born-prob.md)

## Sources

- R. de Wolf, *Quantum Computing: Lecture Notes*, [arXiv:1907.09415v6](https://arxiv.org/abs/1907.09415v6), §4.6, exact case following Fig. 4.2.
- R. Cleve, A. Ekert, C. Macchiavello and M. Mosca, “Quantum algorithms revisited”, [arXiv:quant-ph/9708016v1](https://arxiv.org/abs/quant-ph/9708016v1), §5, first paragraph after Eq. (5.1).
