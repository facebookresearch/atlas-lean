# Quadratic diameter upper bound for the LRX generating set of $S_n$

For every integer $n \ge 2$, the LRX Cayley graph $\mathrm{Cay}(S_n, \{(1\,2), (1\,2\,\dots\,n)^{\pm 1}\})$ proves to have diameter at most $3\binom{n}{2} = \frac{3}{2} n(n - 1)$.

For every integer $n \ge 2$, the diameter of the undirected LRX Cayley graph $\mathrm{Cay}(S_n, S_{\mathrm{LRX}})$ satisfies the quadratic upper bound

$$\mathrm{diam}\bigl(\mathrm{Cay}(S_n, S_{\mathrm{LRX}})\bigr) \le 3\binom{n}{2} = \frac{3}{2} n(n - 1).$$

As proved in Diaconis and Saloff-Coste (1993, Section 3, Example 1), inserting elements one by one into a sorted block at the bottom of the deck by rotating the next target element to the top, bubbling it past the unsorted prefix using alternating transpositions $X$ and cyclic shifts $L$, and rotating the enlarged block back to the bottom requires at most $3(n - i)$ steps at stage $i$ and therefore at most $3\binom{n}{2}$ steps in total.

## Depends on

- [LRX cycle-plus-transposition Cayley graph of the symmetric group](lrx-cycle-transposition-cayley-graph.md)

## Proof depends on

- [LRX cycle-plus-transposition Cayley graph of the symmetric group](lrx-cycle-transposition-cayley-graph.md)

## Sources

- P. Diaconis and L. Saloff-Coste, *Comparison techniques for random walk on finite groups*, Ann. Probab. 21(4) (1993), 2131–2156, Section 3, Example 1 (p. 2139), [DOI: 10.1214/aop/1176989013](https://doi.org/10.1214/aop/1176989013).
- J. R. Driscoll and M. L. Furst, *Computing short generator sequences*, Inform. and Comput. 72(2) (1987), 117–132, [DOI: 10.1016/0890-5401(87)90043-5](https://doi.org/10.1016/0890-5401(87)90043-5).
