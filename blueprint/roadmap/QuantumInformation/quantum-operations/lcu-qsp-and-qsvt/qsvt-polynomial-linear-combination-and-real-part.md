# QSVT for bounded definite-parity real polynomials

A real polynomial of definite parity bounded by $1$ on $[-1, 1]$ is implemented exactly on a block-encoded Hermitian operator by QSVT with one extra ancilla qubit, using $\deg P$ queries.

Let $U$ be an $(\alpha, 0)$ block encoding of a Hermitian operator $H$ on a finite-dimensional Hilbert space ($\alpha > 0$, $\|H\| \le \alpha$), with projector $\Pi = |0\rangle\langle 0|_a \otimes I$.

(Definite-parity real polynomial) If $P \in \mathbb{R}[x]$ has degree $d \ge 1$, definite parity $d \bmod 2$, and $|P(x)| \le 1$ for all $x \in [-1, 1]$, then using one additional ancilla qubit and a controlled-$U_\Phi / U_{-\Phi}$ LCU average $\frac{1}{2}(U_\Phi + U_{-\Phi})$ (where $\operatorname{Re}(P_{\mathbb{C}}) = P$), one obtains an exact $(1, 0)$ block encoding of $P(H/\alpha)$ using $d$ queries to $U, U^\dagger$.

## Proof sketch

By Gilyén–Su–Low–Wiebe's Theorem 5 on real polynomials achievable by QSP, any bounded real definite-parity polynomial $P$ is the real part of a QSP-achievable complex polynomial $P_{\mathbb{C}}$ with phase sequence $\Phi$. Negating the phases gives $U_{-\Phi}$ implementing $P_{\mathbb{C}}^*$, so the symmetric two-term LCU $\frac{1}{2}(U_\Phi + U_{-\Phi})$ implements $\frac{1}{2}(P_{\mathbb{C}} + P_{\mathbb{C}}^*) = P$ with $\ell_1$-weight $1$.

## Depends on

- [Quantum singular value transformation (QSVT) theorem](quantum-singular-value-transformation-theorem.md)
- [Linear combination of block-encodings lemma](lcu-block-encoding-lemma.md)

## Proof depends on

- [Quantum signal processing (QSP) theorem](quantum-signal-processing-theorem.md)
- [Real polynomials achievable by quantum signal processing](qsp-achievable-real-polynomials.md)
- [Linear combination of block-encodings lemma](lcu-block-encoding-lemma.md)

## Sources

- A. Gilyén, Y. Su, G. H. Low and N. Wiebe, *Quantum singular value transformation and beyond: exponential improvements for quantum matrix arithmetics*, Proc. 51st Annual ACM STOC (2019), 193–204 (full version arXiv:1806.01838v1, Corollary 18). <https://doi.org/10.1145/3313276.3316366>
