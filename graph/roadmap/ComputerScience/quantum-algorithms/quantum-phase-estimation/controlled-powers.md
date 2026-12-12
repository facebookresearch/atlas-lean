# Controlled powers of a unitary

Let $U$ be a unitary on a finite-dimensional quantum register and let $N$ be a positive integer. The controlled-power operator $\Lambda_N(U)$ has an $N$-dimensional control register. Its action on control basis states $|j\rangle$ and target states $|v\rangle$ is

$$
\Lambda_N(U)(|j\rangle\otimes|v\rangle)=|j\rangle\otimes U^j|v\rangle,
\qquad 0\le j<N.
$$

For $N=2^n$, the power queries supplied to phase estimation are the controlled gates for $U^{2^r}$, one for each bit position $0\le r<n$. The gate controlled by the bit of weight $2^r$ applies $U^{2^r}$ if that bit is one and the identity if it is zero. Together the gates apply the power selected by $j$.

## Depends on

- [Coherent control of a circuit](../../../QuantumInformation/quantum-operations/finite-unitary-quantum-circuits/controlled.md)

## Proof depends on

None.

## Sources

- G. Brassard, P. Høyer, M. Mosca and A. Tapp, “Quantum amplitude amplification and estimation”, *Contemporary Mathematics* **305** (2002), 53–74; [arXiv:quant-ph/0005055v1](https://arxiv.org/abs/quant-ph/0005055v1), Eq. (14).
- R. de Wolf, *Quantum Computing: Lecture Notes*, [arXiv:1907.09415v6](https://arxiv.org/abs/1907.09415v6), §4.6, step 3 and Fig. 4.2.
