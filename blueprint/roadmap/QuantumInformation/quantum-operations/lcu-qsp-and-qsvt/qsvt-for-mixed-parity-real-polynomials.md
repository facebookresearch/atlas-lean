# QSVT for bounded real polynomials of mixed parity

A bounded real polynomial of mixed parity is implemented with subnormalization $2$ by combining its even and odd parts.

Let $U$ be an $(\alpha, 0)$ block encoding of a Hermitian operator $H$ on a finite-dimensional Hilbert space ($\alpha > 0$, $\|H\| \le \alpha$), with projector $\Pi = |0\rangle\langle 0|_a \otimes I$.

(Mixed-parity real polynomial) If $P \in \mathbb{R}[x]$ has degree $d \ge 1$ and $|P(x)| \le 1$ for all $x \in [-1, 1]$ (without definite parity), decompose $P(x) = P_{\mathrm{even}}(x) + P_{\mathrm{odd}}(x)$ where $P_{\mathrm{even}}(x) = \frac{1}{2}(P(x) + P(-x))$ and $P_{\mathrm{odd}}(x) = \frac{1}{2}(P(x) - P(-x))$ each satisfy $|P_{\mathrm{even}}(x)|, |P_{\mathrm{odd}}(x)| \le 1$ on $[-1, 1]$. Applying the definite-parity construction (Corollary 18) to each part and combining via a two-term LCU gives an exact $(2, 0)$ block encoding of $P(H/\alpha)$ (i.e., a $(1, 0)$ block encoding of $\frac{1}{2} P(H/\alpha)$) using $d$ queries to controlled-$U, U^\dagger$.

## Proof sketch

Apply the definite-parity case to $P_{\mathrm{even}}$ and $P_{\mathrm{odd}}$ and combine the two block-encodings with the linear-combination lemma.

## Depends on

- [QSVT for bounded definite-parity real polynomials](qsvt-polynomial-linear-combination-and-real-part.md)

## Proof depends on

- [QSVT for bounded definite-parity real polynomials](qsvt-polynomial-linear-combination-and-real-part.md)
- [Linear combination of block-encodings lemma](lcu-block-encoding-lemma.md)

## Sources

- A. Gilyén, Y. Su, G. H. Low and N. Wiebe, *Quantum singular value transformation and beyond: exponential improvements for quantum matrix arithmetics*, Proc. 51st Annual ACM STOC (2019), 193–204 (full version arXiv:1806.01838v1, Theorem 56). <https://doi.org/10.1145/3313276.3316366>
