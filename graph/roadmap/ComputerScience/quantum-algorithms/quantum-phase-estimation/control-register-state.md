# Control register after the controlled powers

Let $U|u\rangle=e^{2\pi i\varphi}|u\rangle$, where $U$ is unitary, $|u\rangle$ is a normalized target state and $0\le\varphi<1$. Start the $n$ control qubits of the phase-estimation circuit at zero, and write $N=2^n$. After the Hadamard gates and the controlled powers, but before the inverse Fourier transform, the joint state is

$$
\left(\frac{1}{\sqrt N}\sum_{j=0}^{N-1}e^{2\pi i j\varphi}|j\rangle\right)\otimes |u\rangle.
$$

## Depends on

- [The Hadamard transform on the control qubits](../deutsch-jozsa-and-bernstein-vazirani-algorithms/hadamard.md)
- [Controlled powers of a unitary](controlled-powers.md)

## Proof depends on

- [Action of a Hadamard gate on a zero bit](../../../QuantumInformation/quantum-operations/finite-unitary-quantum-circuits/hadamard-on-basis-zero.md)
- [Powers of a linear endomorphism on an eigenvector](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvector-power-action.md): $U^j|u\rangle=e^{2\pi i j\varphi}|u\rangle$.

## Sources

- R. de Wolf, *Quantum Computing: Lecture Notes*, [arXiv:1907.09415v6](https://arxiv.org/abs/1907.09415v6), §4.6, steps 2–3 and the control state following Fig. 4.2.
- R. Cleve, A. Ekert, C. Macchiavello and M. Mosca, “Quantum algorithms revisited”, [arXiv:quant-ph/9708016v1](https://arxiv.org/abs/quant-ph/9708016v1), §5, Eq. (5.1); the normalization is explicit in de Wolf.
- Mathlib, [powers on a fixed eigenvector](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Eigenspace/Basic.lean#L476 "Module.End.HasEigenvector.pow_apply").
