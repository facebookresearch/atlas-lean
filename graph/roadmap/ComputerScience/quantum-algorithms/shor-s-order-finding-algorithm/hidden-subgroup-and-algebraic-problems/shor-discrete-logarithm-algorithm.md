# Shor's quantum algorithm for discrete logarithms

Shor showed that discrete logarithms in the multiplicative group of a prime field can be computed by a bounded-error quantum algorithm in time polynomial in the bit length of the prime, by Fourier sampling over a two-dimensional group.

**Theorem (Shor, 1994/1997).** There is a quantum algorithm which, given a prime $p$, a generator $g$ of the cyclic group $(\mathbb{Z}/p\mathbb{Z})^{\times}$ and an element $x \in (\mathbb{Z}/p\mathbb{Z})^{\times}$, runs in time polynomial in $\log p$ and outputs, with probability at least a positive constant (hence, after $O(1)$ repetitions, with probability at least $2/3$), the unique $r \in \{0, \dots, p - 2\}$ with $g^r \equiv x \pmod{p}$.

## Expansion

The algorithm prepares $\frac{1}{p-1}\sum_{a, b = 0}^{p-2} |a\rangle |b\rangle |g^a x^{-b} \bmod p\rangle$, applies the quantum Fourier transform over $\mathbb{Z}_{p-1}$ (or, as in Shor's paper, an approximate transform over $\mathbb{Z}_q$ with $q$ a power of two near $p$) to both index registers and measures $(c, d)$. Since $g^a x^{-b}$ depends only on $a - r b$, the outcome satisfies $d \equiv r c \pmod{p-1}$ with good probability, and $r$ is recovered when $c$ is invertible modulo $p - 1$ (otherwise by combining a few samples). Shor's analysis bounds the probability mass on good pairs when the transform is taken over a power of two.

Key unstated prerequisites needed before this node is ready for formalization:

- Modular exponentiation by reversible circuits of polynomial size.
- Fourier sampling over $\mathbb{Z}_{p-1} \times \mathbb{Z}_{p-1}$, or its approximation over a power of two, with Shor's probability estimate.
- Recovery of $r$ from linear congruences modulo $p - 1$.

## Depends on

- [Shor period finding: outcome distribution and order recovery](../../shor-period-finding-outcome-distribution-and-order-recovery.md)
- [Quantum Fourier transform matrix](../../../../QuantumInformation/quantum-operations/quantum-fourier-transform/qft-matrix.md)

## Proof depends on

- [Shor period finding: outcome distribution and order recovery](../../shor-period-finding-outcome-distribution-and-order-recovery.md)
- [Quantum Fourier transform matrix](../../../../QuantumInformation/quantum-operations/quantum-fourier-transform/qft-matrix.md)

## Sources

- P. W. Shor, “Polynomial-Time Algorithms for Prime Factorization and Discrete Logarithms on a Quantum Computer”, *SIAM Journal on Computing* 26(5) (1997), 1484–1509, [doi:10.1137/s0097539795293172](https://doi.org/10.1137/s0097539795293172) (Section 6 (discrete logarithms: prime case)).
