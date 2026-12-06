# Robust oblivious amplitude amplification

If $\Pi W \Pi$ is only $\delta$-close to $\sin(\theta)\,|0\rangle\langle 0|_a \otimes U$, oblivious amplitude amplification still yields a block-encoding of $U$ with error $O((2k+1)\delta)$.

Let $\mathcal{H}_a$ and $\mathcal{H}$ be finite-dimensional complex Hilbert spaces of positive dimensions, let $\Pi = |0\rangle\langle 0|_a \otimes I_{\mathcal{H}}$, and let $R = 2\Pi - I$ be the reflection about the good ancilla subspace. Suppose $W$ is a unitary on $\mathcal{H}_a \otimes \mathcal{H}$, $U$ is a unitary on $\mathcal{H}$, and $\theta \in (0, \pi/2]$ is a constant independent of $|\psi\rangle$ such that for every unit vector $|\psi\rangle \in \mathcal{H}$,

$$
W(|0\rangle_a \otimes |\psi\rangle) = \sin(\theta)\,|0\rangle_a \otimes U|\psi\rangle + \cos(\theta)\,|\Phi^\perp(\psi)\rangle, \qquad \Pi|\Phi^\perp(\psi)\rangle = 0.
$$

(Robust oblivious amplitude amplification) If instead $\|\Pi W \Pi - \sin(\theta)\,|0\rangle\langle 0|_a \otimes U\| \le \delta$ with $U$ unitary and $\sin((2k+1)\theta) = 1$, then setting $A_k = (-W R W^\dagger R)^k W$ gives $\|\Pi A_k \Pi - |0\rangle\langle 0|_a \otimes U\| = O((2k+1)\delta)$ (specifically at most $O(\delta)$ when $k = O(1)$).

## Proof sketch

Bound the perturbation of the Chebyshev polynomial $T_{2k+1}$ of the singular values of $\Pi W \Pi$.

## Depends on

- [Oblivious amplitude amplification](oblivious-amplitude-amplification.md)

## Proof depends on

- [Oblivious amplitude amplification](oblivious-amplitude-amplification.md)

## Sources

- A. Gilyén, Y. Su, G. H. Low and N. Wiebe, *Quantum singular value transformation and beyond: exponential improvements for quantum matrix arithmetics*, Proc. 51st Annual ACM STOC (2019), 193–204 (full version arXiv:1806.01838v1, Theorem 28). <https://doi.org/10.1145/3313276.3316366>
