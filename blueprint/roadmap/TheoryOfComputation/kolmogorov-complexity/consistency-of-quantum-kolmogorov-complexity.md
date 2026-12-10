# Consistency of quantum Kolmogorov complexity

This page asks whether quantum Kolmogorov complexity agrees with the length of a shortest program for a pure state that a program computes exactly. If it does, approximate descriptions do not beat exact ones.

Let $U$ be the reference universal quantum Turing machine. For a classical program $p$ and an auxiliary input $y$, $U(p,y)$ is the pure state on the output tape at halting, and $l(p)$ is the length of $p$. The quantum Kolmogorov complexity is $K(|x\rangle\mid y)=\min_{p}\{\,l(p)+\lceil-\log|\langle z\mid x\rangle|^{2}\rceil : U(p,y)=|z\rangle\,\}$. A pure state $|x\rangle$ is *directly computable* given $y$ when there is a program $p$ with $U(p,y)=|x\rangle$. An orthonormal basis $\mathcal B$ is directly computable given $y$ when its vectors are directly computable given $y$ and a program makes $U$ enumerate them from $y$. Then $K(\mathcal B\mid y)$ is the length of a shortest such program.

**Theorem (Consistency).** For the reference machine $U$: if $|x\rangle$ is a vector of a directly computable orthonormal basis $\mathcal B$ given $y$, then $K(|x\rangle\mid y)$ equals $\min_p\{l(p):U(p,y)=|x\rangle\}$ up to an additive $K(\mathcal B\mid y)$.

## Depends on

- [Kolmogorov complexity](k.md)
- [Quantum Kolmogorov complexity of a pure state](quantum-kolmogorov-complexity-of-a-pure-state.md)

## Proof depends on

None.

## Sources

- Paul M. B. Vitányi, "Quantum Kolmogorov Complexity Based on Classical Descriptions", *IEEE Transactions on Information Theory*, 2001, https://doi.org/10.1109/18.945258; numbering from arXiv:quant-ph/0102108v2 (Theorem 2 (Consistency), Section 'Consistency with Classical Complexity').
