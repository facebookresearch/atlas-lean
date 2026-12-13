# Roth's lower bound for the discrepancy of anchored boxes

For every N ≥ 2 points in the unit square, the mean square over anchored rectangles of the difference between point count and N times area is at least a constant times log N.

**Theorem (Roth, 1954).** For an integer $N \ge 2$ and points $P_1, \dots, P_N \in [0, 1]^2$, not necessarily distinct, let $D(x) = \#\{i : P_i \in [0, x_1) \times [0, x_2)\} - N x_1 x_2$ for $x = (x_1, x_2) \in [0, 1]^2$ (the unnormalized local discrepancy, counted with multiplicity). There is an absolute constant $c > 0$ such that for every $N \ge 2$ and all such points,

$$
\int_{[0,1]^2} D(x)^2 \, dx \;\ge\; c \log N.
$$

Equivalently $\|D\|_{L^2} \ge \sqrt{c \log N}$, and hence $\sup_x |D(x)| \ge \sqrt{c\log N}$. In the star-discrepancy normalization, where the local discrepancy is $D(x)/N$, the $L^2$ norm of the normalized local discrepancy is at least $\sqrt{c\log N}/N$.

## Expansion

Choose the integer $m$ with $2N \le 2^m < 4N$. For each $r = (r_1, r_2) \in \mathbb{Z}_{\ge 0}^2$ with $r_1 + r_2 = m$ ($m + 1$ choices), the dyadic rectangles $R = I \times J$ with $|I| = 2^{-r_1}$, $|J| = 2^{-r_2}$ (half-open) partition $[0, 1)^2$ into $2^m \ge 2N$ cells, so at least $2^{m-1}$ contain no point. For a cell let $h_R(x) = H_I(x_1) H_J(x_2)$, where $H_I$ is $+1$ on the left half of $I$, $-1$ on the right half and $0$ outside, and put $f_r = -\sum_{R \text{ empty}} h_R$. For an empty $R$ the counting term integrates to zero: each point contributes $\int \mathbf{1}[x_1 > p_1] H_I \cdot \int \mathbf{1}[x_2 > p_2] H_J$, and a factor vanishes unless $p \in R$. The area term gives $\int_R x_1 x_2 h_R = (-|I|^2/4)(-|J|^2/4) = |R|^2/16$. Hence $\langle D, f_r \rangle \ge 2^{m-1} \cdot N \cdot 2^{-2m}/16 = N 2^{-m}/32 > 1/128$.

The functions $f_r$ for distinct shapes are orthogonal (orthogonality of Haar functions of different scales in one coordinate), and each satisfies $|f_r| \le 1$, so $F = \sum_r f_r$ has $\|F\|_2^2 \le m + 1$ while $\langle D, F \rangle \ge (m+1)/128$. By Cauchy–Schwarz $\|D\|_2 \ge \sqrt{m+1}/128$, and $m + 1 \ge \log_2 N$, giving $c = 1/(128^2 \ln 2)$ for natural logarithms. The same orthogonal-function method gives $c_k (\log N)^{k-1}$ for the mean square in $[0, 1]^k$.

Key unstated prerequisites needed before this node is ready for formalization:

- Haar functions on dyadic intervals and their orthogonality
- Counting empty dyadic rectangles of a fixed shape
- Cauchy–Schwarz duality in $L^2([0,1]^2)$

## Depends on

- [Star discrepancy](../../../../Analysis/numerical-analysis/quasi-monte-carlo-integration/star-discrepancy.md)

## Proof depends on

- [Star discrepancy](../../../../Analysis/numerical-analysis/quasi-monte-carlo-integration/star-discrepancy.md)
- [Haar function](../../../../Analysis/harmonic-analysis/wavelets/haar-system/haar-function.md)
- [Orthonormality of the Haar system](../../../../Analysis/harmonic-analysis/wavelets/haar-system/integral-haar-system-mul-haar-system.md)

## Sources

- K. F. Roth, "On irregularities of distribution", *Mathematika* 1(2) (1954), 73–79, [https://doi.org/10.1112/s0025579300000541](https://doi.org/10.1112/s0025579300000541) (main theorem: the mean-square bound for the local discrepancy of N points in the unit square).
