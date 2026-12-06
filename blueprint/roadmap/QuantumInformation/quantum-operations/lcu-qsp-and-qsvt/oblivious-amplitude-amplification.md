# Oblivious amplitude amplification

When a unitary $W$ maps $|0\rangle_a \otimes |\psi\rangle$ to $\sin(\theta)\,|0\rangle_a \otimes U|\psi\rangle + \cos(\theta)\,|\Phi^\perp(\psi)\rangle$ for unitary $U$ and known $\theta \in (0, \pi/2]$, the oblivious iterate $-W R W^\dagger R$ ($R = 2|0\rangle\langle 0|_a \otimes I - I$) amplifies the good amplitude to $\sin((2k+1)\theta)$ without knowing $|\psi\rangle$.

Let $\mathcal{H}_a$ and $\mathcal{H}$ be finite-dimensional complex Hilbert spaces of positive dimensions, let $\Pi = |0\rangle\langle 0|_a \otimes I_{\mathcal{H}}$, and let $R = 2\Pi - I$ be the reflection about the good ancilla subspace. Suppose $W$ is a unitary on $\mathcal{H}_a \otimes \mathcal{H}$, $U$ is a unitary on $\mathcal{H}$, and $\theta \in (0, \pi/2]$ is a constant independent of $|\psi\rangle$ such that for every unit vector $|\psi\rangle \in \mathcal{H}$,

$$
W(|0\rangle_a \otimes |\psi\rangle) = \sin(\theta)\,|0\rangle_a \otimes U|\psi\rangle + \cos(\theta)\,|\Phi^\perp(\psi)\rangle, \qquad \Pi|\Phi^\perp(\psi)\rangle = 0.
$$

**(1)** (Exact oblivious amplitude amplification) For every integer $k \ge 0$ and every unit $|\psi\rangle \in \mathcal{H}$,

$$
(-W R W^\dagger R)^k W(|0\rangle_a \otimes |\psi\rangle) = \sin\bigl((2k + 1)\theta\bigr)\,|0\rangle_a \otimes U|\psi\rangle + \cos\bigl((2k + 1)\theta\bigr)\,|\Phi^\perp(\psi)\rangle.
$$

In particular, when $\sin(\theta) = 1/2$ ($\theta = \pi/6$), a single step $k = 1$ gives $-W R W^\dagger R W(|0\rangle_a \otimes |\psi\rangle) = |0\rangle_a \otimes U|\psi\rangle$ with probability $1$.

**(2)** (Robust oblivious amplitude amplification) If instead $\|\Pi W \Pi - \sin(\theta)\,|0\rangle\langle 0|_a \otimes U\| \le \delta$ with $U$ unitary and $\sin((2k+1)\theta) = 1$, then setting $A_k = (-W R W^\dagger R)^k W$ gives $\|\Pi A_k \Pi - |0\rangle\langle 0|_a \otimes U\| = O((2k+1)\delta)$ (specifically at most $O(\delta)$ when $k = O(1)$).

## Proof sketch

Jordan's lemma on the two projections $\Pi$ and $W \Pi W^\dagger$ (or direct calculation using $\Pi W \Pi = \sin(\theta)\,|0\rangle\langle 0|_a \otimes U$ and unitarity of $U$) shows that for every $|\psi\rangle$, the two-dimensional subspace $\operatorname{span}\{|0\rangle_a \otimes U|\psi\rangle,\, |\Phi^\perp(\psi)\rangle\}$ is invariant under $W R W^\dagger$ and $R$, with $-W R W^\dagger R$ acting as a rotation by angle $2\theta$. The identity for $k$ steps follows by induction; Part 2 follows by bounding the perturbation of the $k$-th Chebyshev polynomial $T_{2k+1}$ of the singular values.

## Depends on

- [Block encoding](../../../ComputerScience/quantum-algorithms/shor-s-order-finding-algorithm/fourier-transforms-block-encodings-and-error-budgets/block-encodings-and-their-products/is-block-encoding.md)
- [Amplitude amplification](../../../ComputerScience/quantum-algorithms/amplitude-amplification.md)

## Proof depends on

- [Amplitude amplification](../../../ComputerScience/quantum-algorithms/amplitude-amplification.md)
- [Product of block-encodings under a norm bound](../../../ComputerScience/quantum-algorithms/shor-s-order-finding-algorithm/fourier-transforms-block-encodings-and-error-budgets/block-encodings-and-their-products/mul-of-norm-le.md)

## Sources

- D. W. Berry, A. M. Childs, R. Cleve, R. Kothari and R. D. Somma, *Exponential improvement in precision for simulating sparse Hamiltonians*, Proc. 46th ACM STOC (2014), 283–292, Lemmas 3.6 and 3.8. <https://doi.org/10.1145/2591796.2591854>
- A. Gilyén, Y. Su, G. H. Low and N. Wiebe, *Quantum singular value transformation and beyond: exponential improvements for quantum matrix arithmetics*, Proc. 51st ACM STOC (2019), 193–204, Theorem 28. <https://doi.org/10.1145/3313276.3316366>
