# Gates–Papadimitriou upper bound for the pancake diameter

For every $n \ge 2$, every permutation in $S_n$ can be sorted by at most $(5n + 5)/3$ prefix reversals, establishing $f(n) \le (5n + 5)/3$.

For every integer $n \ge 2$, the diameter $f(n)$ of the pancake Cayley graph $P_n$ satisfies

$$f(n) \le \frac{5n + 5}{3}.$$

Whereas the naive largest-element-first algorithm requires at most $2n - 3$ flips ($n \ge 3$), the Gates–Papadimitriou algorithm tracks maximal contiguous blocks of adjacent values and performs a case analysis showing that at least three new adjacencies are created for every five prefix reversals on average.

## Depends on

- [Pancake Cayley graph and pancake number](pancake-cayley-graph.md)

## Proof depends on

- [Pancake Cayley graph and pancake number](pancake-cayley-graph.md)

## Sources

- W. H. Gates and C. H. Papadimitriou, *Bounds for sorting by prefix reversal*, Discrete Math. 27(1) (1979), 47–57, Theorem 1, [DOI: 10.1016/0012-365x(79)90068-2](https://doi.org/10.1016/0012-365x(79)90068-2).
