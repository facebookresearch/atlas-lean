# Phase-estimation readout within one grid spacing

Let $N=2^n>2$, let $0\le\varphi<1$, and run phase estimation with $n$ control qubits, controlled powers of a unitary $U$, and a normalized eigenstate of $U$ with eigenvalue $e^{2\pi i\varphi}$. If $B\in\{0,\ldots,N-1\}$ is the measured label, then

$$
\Pr\!\left[d(B/N,\varphi)\le 1/N\right]\ge \frac{8}{\pi^2},
\qquad d(x,y)=\min_{z\in\mathbb Z}|x-y+z|.
$$

The event allows either of the two grid points bracketing an off-grid phase, with labels interpreted modulo $N$; it does not require the nearer of the two.

## Depends on

- [Phase-estimation circuit](circuit.md)

## Proof depends on

- [Exact readout of a binary eigenphase](exact-readout.md)
- [Probability of a phase-estimation outcome](outcome-probability.md)
- [Closed form of the phase-estimation coefficient](../phase-estimation-coefficient-bound/pe-amp-eq-div.md): the proof of Theorem 11 adds the probabilities of the bracketing labels and bounds their sum at its midpoint minimum.

## Sources

- G. Brassard, P. Høyer, M. Mosca and A. Tapp, “Quantum amplitude amplification and estimation”, *Contemporary Mathematics* **305** (2002), 53–74; [arXiv:quant-ph/0005055v1](https://arxiv.org/abs/quant-ph/0005055v1), Definitions 8–9, Lemma 10 and Theorem 11, case $k=1$, $M>2$.
