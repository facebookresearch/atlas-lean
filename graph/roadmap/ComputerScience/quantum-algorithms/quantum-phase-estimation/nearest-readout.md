# Nearest binary phase estimate

Let $U$ be unitary and let $|u\rangle$ be a normalized eigenstate with eigenvalue $e^{2\pi i\varphi}$, where $0\le\varphi<1$. Run phase estimation on $|u\rangle$ with $n$ control qubits and the controlled gates for $U^{2^r}$, $0\le r<n$. Write $N=2^n$ and let $B\in\{0,\ldots,N-1\}$ be the measured label. If $N\varphi$ is not an integer, the probability that $B/N$ is a nearest grid point to $\varphi$ is at least $4/\pi^2$:

$$
\Pr\!\left[d(\varphi,B/N)=\min_{0\le b<N}d(\varphi,b/N)\right]\ge\frac{4}{\pi^2}.
$$

Here $b$ ranges over integers and $d(x,y)=\min_{z\in\mathbb Z}|x-y+z|$ is distance modulo one. If two grid points are equally near, either counts as a nearest estimate.

## Depends on

- [Phase-estimation circuit](circuit.md)

## Proof depends on

- [Probability of a phase-estimation outcome](outcome-probability.md)
- [Coefficient bound at an offset of at most half a grid spacing](../phase-estimation-coefficient-bound/four-div-pi-sq-le-norm-sq-pe-amp-two-pow.md)

## Sources

- R. Cleve, A. Ekert, C. Macchiavello and M. Mosca, “Quantum algorithms revisited”, *Proc. R. Soc. Lond. A* **454** (1998), 339–354; [arXiv:quant-ph/9708016v1](https://arxiv.org/abs/quant-ph/9708016v1), §5, Eqs. (5.2)–(5.4) (best binary approximation, with the half-spacing endpoint included), and Appendix C (labels modulo the register size).
- G. Brassard, P. Høyer, M. Mosca and A. Tapp, “Quantum amplitude amplification and estimation”, [arXiv:quant-ph/0005055v1](https://arxiv.org/abs/quant-ph/0005055v1), Definition 9 (circular distance).
