# QSVT for bounded complex polynomials

A complex polynomial bounded by $1$ on $[-1, 1]$ is implemented with subnormalization $4$, or $2$ for definite parity, by splitting it into real and imaginary parts.

Let $U$ be an $(\alpha, 0)$ block encoding of a Hermitian operator $H$ on a finite-dimensional Hilbert space ($\alpha > 0$, $\|H\| \le \alpha$), with projector $\Pi = |0\rangle\langle 0|_a \otimes I$.

(Complex polynomial) Splitting $P = \operatorname{Re}(P) + i \operatorname{Im}(P)$ for $P \in \mathbb{C}[x]$ with $|P(x)| \le 1$ on $[-1, 1]$ yields a $(4, 0)$ block encoding of $P(H/\alpha)$ (or $(2, 0)$ when $P$ has definite parity).

## Proof sketch

Apply the real-polynomial cases to $\operatorname{Re}P$ and $\operatorname{Im}P$ and combine them with the linear-combination lemma.

## Depends on

- [QSVT for bounded real polynomials of mixed parity](qsvt-for-mixed-parity-real-polynomials.md)

## Proof depends on

- [QSVT for bounded real polynomials of mixed parity](qsvt-for-mixed-parity-real-polynomials.md)
- [Linear combination of block-encodings lemma](lcu-block-encoding-lemma.md)

## Sources

- A. Gilyén, Y. Su, G. H. Low and N. Wiebe, *Quantum singular value transformation and beyond: exponential improvements for quantum matrix arithmetics*, Proc. 51st Annual ACM STOC (2019), 193–204 (full version arXiv:1806.01838v1, Corollary 18 and Theorem 56). <https://doi.org/10.1145/3313276.3316366>
