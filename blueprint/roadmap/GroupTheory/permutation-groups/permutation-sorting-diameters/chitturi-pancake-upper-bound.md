# Chitturi et al. $(18/11)n$ upper bound for the pancake diameter

The pancake diameter satisfies $f(n) \le \frac{18}{11} n + O(1)$ for all $n \ge 2$, improving the Gates–Papadimitriou constant from $5/3 \approx 1.6667$ to $18/11 \approx 1.6364$.

There exists an absolute constant $C > 0$ such that for every integer $n \ge 2$, the diameter $f(n)$ of the pancake Cayley graph $P_n$ obeys

$$f(n) \le \frac{18}{11} n + C.$$

The algorithm of Chitturi et al. refines the block-and-singleton potential function of Gates and Papadimitriou through a bounded-lookahead search over local adjacency configurations, showing that an amortized ratio of at most $18/11$ flips per removed breakpoint is always attainable.

## Depends on

- [Pancake Cayley graph and pancake number](pancake-cayley-graph.md)

## Proof depends on

- [Pancake Cayley graph and pancake number](pancake-cayley-graph.md)
- [Gates–Papadimitriou upper bound for the pancake diameter](gates-papadimitriou-pancake-upper-bound.md)

## Expansion

Decompose into: (1) formal definition of maximal strips (blocks), singletons, and the extended breakpoint potential $\Phi(\pi)$ tracking both breakpoints and free singletons, (2) verification of the finite table of local lookahead move sequences achieving amortized cost at most $18/11$ flips per unit decrease in $\Phi$, and (3) termination argument handling the final $O(1)$ blocks.

## Sources

- B. Chitturi, W. Fahle, Z. Meng, L. Morales, C. O. Shields, I. H. Sudborough, and W. Voit, *An $(18/11)n$ upper bound for sorting by prefix reversals*, Theoret. Comput. Sci. 410(36) (2009), 3372–3390, Theorem 1, [DOI: 10.1016/j.tcs.2008.04.045](https://doi.org/10.1016/j.tcs.2008.04.045).
