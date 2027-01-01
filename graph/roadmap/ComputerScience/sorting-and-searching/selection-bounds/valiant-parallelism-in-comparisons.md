# Valiant: parallelism in comparison problems

Valiant showed that with $n$ comparisons per round, the maximum of $n$ elements can be found and two sorted lists of length $n$ can be merged in $O(\log\log n)$ rounds, and that $\Omega(\log\log n)$ rounds are necessary for the maximum.

**Theorem (Valiant, 1975).** In the parallel comparison model with $p$ processors, an algorithm proceeds in rounds, each consisting of at most $p$ comparisons chosen adaptively on the basis of the outcomes of all previous rounds, with all other computation free. With $p = n$ and $n \ge 4$ (so that $\log_2 \log_2 n \ge 1$): (a) the maximum of $n$ elements of a totally ordered set can be found in $O(\log\log n)$ rounds; (b) two sorted lists of $n$ elements each can be merged in $O(\log\log n)$ rounds; and (c) every algorithm finding the maximum with $n$ comparisons per round needs $\Omega(\log\log n)$ rounds in the worst case.

## Expansion

For the upper bound on maximum finding, the candidates are split into groups whose sizes are chosen so that all pairs within each group can be compared in one round with $n$ comparisons; the group maxima survive, and the number of candidates $c$ shrinks so that $n/c$ roughly squares in each round, giving doubly logarithmic depth. For the lower bound, an adversary maintains a large independent set in the comparison graph of each round, whose elements are all still potential maxima; by Turán's theorem, after a round with $n$ comparisons on $c$ candidates an independent set of size about $c^2/(2n + c)$ remains. Merging uses a similar recursive splitting of the lists.

Key unstated prerequisites needed before this node is ready for formalization:

- The parallel comparison model and comparison trees.
- Turán's theorem on independent sets in sparse graphs.
- Adversary arguments for comparison lower bounds.

## Depends on

- [Comparison trees](../algorithm-analysis-models/comparison-trees.md)

## Proof depends on

- [Comparison trees](../algorithm-analysis-models/comparison-trees.md)

## Sources

- L. G. Valiant, “Parallelism in Comparison Problems”, *SIAM Journal on Computing* 4(3) (1975), 348–355, [doi:10.1137/0204030](https://doi.org/10.1137/0204030) (main theorems).
