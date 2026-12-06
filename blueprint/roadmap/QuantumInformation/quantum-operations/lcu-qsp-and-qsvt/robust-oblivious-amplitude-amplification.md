# Robust oblivious amplitude amplification

If $\Pi W \Pi$ is only $\delta$-close to $\sin(\theta)\,|0\rangle\langle 0|_a \otimes U$, oblivious amplitude amplification still yields a block-encoding of $U$ with error $O((2k+1)\delta)$.

Let $\mathcal{H}_a$ and $\mathcal{H}$ be finite-dimensional complex Hilbert spaces of positive dimensions, let $\Pi = |0\rangle\langle 0|_a \otimes I_{\mathcal{H}}$, and let $R = 2\Pi - I$ be the reflection about the good ancilla subspace. Let $W$ be a unitary on $\mathcal{H}_a \otimes \mathcal{H}$, $U$ a unitary on $\mathcal{H}$, $k \ge 0$ an integer, $\theta \in (0, \pi/2]$ with $\sin((2k+1)\theta) = 1$, and $\delta \ge 0$ such that $\|\Pi W \Pi - \sin(\theta)\,|0\rangle\langle 0|_a \otimes U\| \le \delta$.

(Robust oblivious amplitude amplification) Setting $A_k = (-W R W^\dagger R)^k W$ gives $\|\Pi A_k \Pi - |0\rangle\langle 0|_a \otimes U\| = O((2k+1)\delta)$.

## Proof sketch

Bound the perturbation of the Chebyshev polynomial $T_{2k+1}$ of the singular values of $\Pi W \Pi$.

## Depends on

- [Oblivious amplitude amplification](oblivious-amplitude-amplification.md)

## Proof depends on

- [Oblivious amplitude amplification](oblivious-amplitude-amplification.md)

## Sources

- A. Gilyén, Y. Su, G. H. Low and N. Wiebe, *Quantum singular value transformation and beyond: exponential improvements for quantum matrix arithmetics*, Proc. 51st Annual ACM STOC (2019), 193–204 (full version arXiv:1806.01838v1, Theorem 28). <https://doi.org/10.1145/3313276.3316366>
