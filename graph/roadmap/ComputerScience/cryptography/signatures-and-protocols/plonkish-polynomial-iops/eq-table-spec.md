# Tabulating the equality polynomial in $O(2^s)$ operations

Let $F$ be a commutative ring,
$s$ a natural number and $r \in F^s$, and read the Boolean values true and false as $1$ and $0$ in
$F$. The list that `eqTable s r` returns consists of the $2^s$ values
$\widetilde{\mathrm{eq}}(r, b)$ of the equality polynomial, one for each $b \in \{0, 1\}^s$: it is
the list of these values in the order of the list `cube s`, which contains every point of
$\{0, 1\}^s$ exactly once (in lexicographic order, $b_0$ most significant). Counting one unit for
each subtraction or multiplication in $F$, the computation costs exactly
$2^{s+1} + s - 2 \le 3 \cdot 2^s$.

## Sources

- J. Thaler, *Proofs, Arguments, and Zero-Knowledge*, Foundations and Trends in Privacy and Security 4 (2022) 117–660, numbering of the manuscript of 18 July 2023 on the author's homepage (the version read): proof of Lemma 3.8, p. 31, which builds the table of the values $\chi_w(r) = \prod_{i=1}^{v} \bigl(r_i w_i + (1 - r_i)(1 - w_i)\bigr)$ (Equation (3.2), p. 29), $w \in \{0, 1\}^v$, by this memoization in time $O(2^v)$, for a positive integer $v$ and $r \in \mathbb{F}^v$ over a finite field $\mathbb{F}$, crediting Vu, Setty, Blumberg and Walfish.
