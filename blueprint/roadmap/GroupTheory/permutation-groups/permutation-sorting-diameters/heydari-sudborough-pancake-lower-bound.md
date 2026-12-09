# Heydari–Sudborough lower bound for the pancake diameter

For every positive integer $n$ divisible by $14$, the pancake diameter satisfies $f(n) \ge \frac{15}{14} n$, improving the $\frac{17}{16} n$ lower bound of Gates and Papadimitriou.

For every integer $n \ge 14$ with $n \equiv 0 \pmod{14}$, there exists a permutation in $S_n$ requiring at least $\frac{15}{14} n$ prefix reversals to sort, so the pancake number satisfies

$$f(n) \ge \frac{15}{14} n.$$

The construction concatenates copies of a $14$-element block with no initial adjacencies and shows by breakpoint accounting that eliminating all breakpoints requires wasted flips, improving the $16$-element block construction of Gates and Papadimitriou (1979, Theorem 2) that gave $f(n) \ge \frac{17}{16} n$ whenever $16 \mid n$.

## Depends on

- [Pancake Cayley graph and pancake number](pancake-cayley-graph.md)

## Proof depends on

- [Pancake Cayley graph and pancake number](pancake-cayley-graph.md)

## Sources

- M. H. Heydari and I. H. Sudborough, *On the diameter of the pancake network*, J. Algorithms 25(1) (1997), 67–94, Theorem 1, [DOI: 10.1006/jagm.1997.0874](https://doi.org/10.1006/jagm.1997.0874).
- W. H. Gates and C. H. Papadimitriou, *Bounds for sorting by prefix reversal*, Discrete Math. 27(1) (1979), 47–57, Theorem 2, [DOI: 10.1016/0012-365x(79)90068-2](https://doi.org/10.1016/0012-365x(79)90068-2).
