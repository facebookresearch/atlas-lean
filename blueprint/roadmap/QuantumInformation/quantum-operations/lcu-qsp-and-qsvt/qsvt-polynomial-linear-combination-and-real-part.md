# QSVT for arbitrary bounded real and complex polynomials

Combining QSVT with one ancilla qubit for real-part extraction and LCU for summing even and odd parts lifts QSVT from QSP-constrained definite-parity polynomials to any real polynomial $P \in \mathbb{R}[x]$ with $|P(x)| \le 1$ on $[-1, 1]$ (with subnormalization $1/2$ for mixed parity, or $1$ for definite parity) using at most $\deg(P)$ calls to $U$ and $U^\dagger$.

Let $U$ be an $(\alpha, 0)$ block encoding of a Hermitian operator $H$ on a finite-dimensional Hilbert space ($\alpha > 0$, $\|H\| \le \alpha$), with projector $\Pi = |0\rangle\langle 0|_a \otimes I$.

**(1)** (Definite-parity real polynomial) If $P \in \mathbb{R}[x]$ has degree $d \ge 1$, definite parity $d \bmod 2$, and $|P(x)| \le 1$ for all $x \in [-1, 1]$, then using one additional ancilla qubit and a controlled-$U_\Phi / U_{-\Phi}$ LCU average $\frac{1}{2}(U_\Phi + U_{-\Phi})$ (where $\operatorname{Re}(P_{\mathbb{C}}) = P$), one obtains an exact $(1, 0)$ block encoding of $P(H/\alpha)$ using $d$ queries to $U, U^\dagger$.

**(2)** (Mixed-parity real polynomial) If $P \in \mathbb{R}[x]$ has degree $d \ge 1$ and $|P(x)| \le 1$ for all $x \in [-1, 1]$ (without definite parity), decompose $P(x) = P_{\mathrm{even}}(x) + P_{\mathrm{odd}}(x)$ where $P_{\mathrm{even}}(x) = \frac{1}{2}(P(x) + P(-x))$ and $P_{\mathrm{odd}}(x) = \frac{1}{2}(P(x) - P(-x))$ each satisfy $|P_{\mathrm{even}}(x)|, |P_{\mathrm{odd}}(x)| \le 1$ on $[-1, 1]$. Applying Part 1 to each part and combining via a two-term LCU gives an exact $(2, 0)$ block encoding of $P(H/\alpha)$ (i.e., a $(1, 0)$ block encoding of $\frac{1}{2} P(H/\alpha)$) using $d$ queries to controlled-$U, U^\dagger$.

**(3)** (Complex polynomial) Splitting $P = \operatorname{Re}(P) + i \operatorname{Im}(P)$ for $P \in \mathbb{C}[x]$ with $|P(x)| \le 1$ on $[-1, 1]$ yields a $(4, 0)$ block encoding of $P(H/\alpha)$ (or $(2, 0)$ when $P$ has definite parity).

## Proof sketch

By Part 2 of the QSP theorem, any bounded real definite-parity polynomial $P$ is the real part of a QSP-achievable complex polynomial $P_{\mathbb{C}}$ with phase sequence $\Phi$. Negating the phases gives $U_{-\Phi}$ implementing $P_{\mathbb{C}}^*$, so the symmetric two-term LCU $\frac{1}{2}(U_\Phi + U_{-\Phi})$ implements $\frac{1}{2}(P_{\mathbb{C}} + P_{\mathbb{C}}^*) = P$ with $\ell_1$-weight $1$. Parts 2 and 3 apply the LCU block-encoding lemma to the even/odd and real/imaginary decompositions.

## Depends on

- [Quantum singular value transformation (QSVT) theorem](quantum-singular-value-transformation-theorem.md)
- [Linear combination of block-encodings lemma](lcu-block-encoding-lemma.md)

## Proof depends on

- [Quantum signal processing (QSP) theorem](quantum-signal-processing-theorem.md)
- [Linear combination of block-encodings lemma](lcu-block-encoding-lemma.md)

## Sources

- A. Gilyén, Y. Su, G. H. Low and N. Wiebe, *Quantum singular value transformation and beyond: exponential improvements for quantum matrix arithmetics*, Proc. 51st ACM STOC (2019), 193–204, Corollary 18 and Theorem 56. <https://doi.org/10.1145/3313276.3316366>
