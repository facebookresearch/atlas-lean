# Probability of a phase-estimation outcome

Run phase estimation with $n$ control qubits, $N=2^n$, controlled powers of a unitary $U$, and a normalized target eigenstate $|u\rangle$ with eigenvalue $e^{2\pi i\varphi}$, where $0\le\varphi<1$. Let $B$ be the measured control label after the inverse Fourier transform. For any integer $0\le b<N$, let $\Delta=\min_{z\in\mathbb Z}|\varphi-b/N+z|$ be the circular distance from the phase to that estimate. The probability of this particular outcome is

$$
\Pr(B=b)=\left|\frac{1}{N}\sum_{j=0}^{N-1}e^{2\pi i j\Delta}\right|^2.
$$

## Depends on

- [Phase-estimation circuit](circuit.md)
- [Phase-estimation coefficient](../phase-estimation-coefficient-bound/pe-amp.md)

## Proof depends on

- [Control register after the controlled powers](control-register-state.md)
- [Quantum Fourier transform matrix](../../../QuantumInformation/quantum-operations/quantum-fourier-transform/qft-matrix.md)
- [Born weight of a basis outcome](../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/finite-state/born-prob.md)

## Sources

- R. Cleve, A. Ekert, C. Macchiavello and M. Mosca, “Quantum algorithms revisited”, [arXiv:quant-ph/9708016v1](https://arxiv.org/abs/quant-ph/9708016v1), §5, Eqs. (5.1)–(5.3) (inverse Fourier amplitudes).
- G. Brassard, P. Høyer, M. Mosca and A. Tapp, “Quantum amplitude amplification and estimation”, [arXiv:quant-ph/0005055v1](https://arxiv.org/abs/quant-ph/0005055v1), Definitions 8–9, the geometric sum in the proof of Lemma 10, and the measurement identity at the start of the proof of Theorem 11.
