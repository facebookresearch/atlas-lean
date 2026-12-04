# The invariant complement of N-fixed vectors

For a finite real orthogonal $G$-representation $V$ in a normal-quotient setting, put $V'=(V^N)^\perp$. Then $V=V^N\oplus V'$ is an orthogonal decomposition into $G$-subrepresentations, and $(V')^N=0$.

## Proof sketch

Choose a finite orthonormal basis $e_i$ of $V^N$, using the existing finite-dimensional orthonormal-basis theorem; the basis is empty when $V^N=0$. The finite sum $p(v)=\sum_i\langle e_i,v\rangle e_i$ belongs to $V^N$, and $v-p(v)$ is orthogonal to its basis and hence to $V^N$. This gives the orthogonal decomposition. Normality makes $V^N$ $G$-invariant. For $w\perp V^N$ and $v\in V^N$, $\langle gw,v\rangle=\langle w,g^{-1}v\rangle=0$, so the complement is $G$-invariant. A vector fixed by $N$ in the complement lies in $V^N\cap(V^N)^\perp$, hence is zero.

## Depends on

- [The quotient representation on N-fixed vectors](normal-fixed-orthogonal-representation.md)

## Proof depends on

- [Every finite-dimensional real or complex inner product space has an orthonormal basis](../../../../../../Analysis/hilbert-spaces/orthonormal-basis-existence-finite-dimensional.md)

## Sources

- M. A. Mandell and J. P. May, Equivariant orthogonal spectra and S-modules, Memoirs of the AMS 159, no. 755 (2002) — [checked source](https://www.math.uchicago.edu/~may/BOOKS/MM.pdf), proof of Proposition 4.12 p. 81, Z=Z^N⊕Z' and V=W⊕V'.
