# Level counts of a lunar number

For a digit array $c_0, \dots, c_n$ in base $b$, the level count $|f_i|$ at a natural number $i$
is the number of indices $k \le n$ with $c_k \ge i$. In the source's range $b \ge 2$ and
$1 \le i \le b - 1$, it is the size of the support of $s_i(f)$, the Boolean polynomial whose
coefficient at $x^k$ is $1$ when $c_k \ge i$ and $0$ otherwise.

The count at level zero is $n+1$: it includes zero digits, even those after the last nonzero
coefficient. For example, the arrays $(0)$ and $(0,0)$ represent the same zero polynomial but
have level-zero counts $1$ and $2$. At positive levels $i \ge b$, the count is zero.

For $b \ge 2$, a lunar number $f$ is not a monomial $t x^m$ (with $t = 0$ allowed) if and only if
$|f_1| \ge 2$. For $1 \le i \le b - 1$, the same criterion for $s_i(f)$ is $|f_i| \ge 2$.

## Sources

- Baily, Dell, Fleischmann, Jackson, Pesikoff, Miller and Reifenberg, *Indecomposability Over the Max-Min Semiring*, Journal of Integer Sequences 28 (2025), Article 25.2.7, Section 2, Definitions 13 and 16, for the positive-level support. The remaining levels use the digit-array convention above.
