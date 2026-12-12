# Estimating an eigenphase to prescribed precision

Let $U$ be a unitary operator and let $|v\rangle$ be a normalized eigenstate with eigenvalue $e^{i\alpha}$, where $\alpha\in(-\pi,\pi]$. Given angular precision $\Delta>0$, the circuit **Estimate** produces an estimate $\widehat\alpha$ with error probability at most $1/3$:

$$
\Pr\!\left[\min_{z\in\mathbb Z}|\widehat\alpha-\alpha+2\pi z|\le\Delta\right]\ge\frac23.
$$

If $U|v\rangle=|v\rangle$, the circuit returns $0$ with probability one. As $\Delta$ tends to zero, it uses $O(1/\Delta)$ calls to controlled-$U$ and its inverse in total, and $O((\log(1/\Delta))^2)$ additional gates.

## Depends on

- [Coherent control of a circuit](../../../QuantumInformation/quantum-operations/finite-unitary-quantum-circuits/controlled.md)

## Proof depends on

- [Phase-estimation circuit](circuit.md)
- [Controlled powers of a unitary](controlled-powers.md)
- [Exact readout of a binary eigenphase](exact-readout.md)
- [Phase-estimation readout within one grid spacing](one-grid-spacing.md)
- [Gate count for the quantum Fourier transform](../../../QuantumInformation/quantum-operations/quantum-fourier-transform/qft-gates-length-le.md)

## Sources

- F. Magniez, A. Nayak, P. C. Richter and M. Santha, “On the hitting times of quantum versus random walks”, *Algorithmica* **63** (2012), 91–116; [arXiv:0808.0084v1](https://arxiv.org/abs/0808.0084v1), §3.2, Theorem 3.3 (**Estimate**). The procedure **Detect** immediately below the theorem uses repeated calls to **Estimate**.
- R. de Wolf, *Quantum Computing: Lecture Notes*, [arXiv:1907.09415v6](https://arxiv.org/abs/1907.09415v6), end of §4.5 and §4.6 after Fig. 4.2 (inverse Fourier circuit and controlled-unitary call count).
- G. Brassard, P. Høyer, M. Mosca and A. Tapp, “Quantum amplitude amplification and estimation”, [arXiv:quant-ph/0005055v1](https://arxiv.org/abs/quant-ph/0005055v1), Definition 9 and Theorem 11 (circular distance and single-spacing success probability).
