# Dor–Zwick: selecting the median in $2.95n$ comparisons

Dor and Zwick showed that the median of $n$ totally ordered elements can be found with at most $2.95n + o(n)$ comparisons, improving the $3n$ bound of Schönhage, Paterson and Pippenger by refined factory and green-factory constructions.

**Theorem (Dor–Zwick, 1999).** There is a comparison-based algorithm that, given $n$ elements of a totally ordered set, finds an element of rank $\lceil n/2 \rceil$ using at most $2.95n + o(n)$ comparisons, in the worst case over all inputs. Consequently the worst-case comparison complexity $V(n)$ of median selection satisfies $V(n) \le 2.95n + o(n)$.

## Expansion

Following Schönhage, Paterson and Pippenger, the algorithm uses factories that produce, at a fixed amortized comparison cost per element, partial orders (hyperpairs) consisting of a center element with many known larger and smaller elements; these are used to discard elements known to be above or below the median. Dor and Zwick improve the factory production costs and introduce green factories that reuse the information from discarded elements, carefully accounting for the comparisons that remain useful, which lowers the constant from $3$ to $2.95$.

Key unstated prerequisites needed before this node is ready for formalization:

- Comparison trees and worst-case comparison complexity of selection.
- Median-of-medians selection and partial orders produced by comparisons.
- Factory constructions for producing hyperpairs at bounded amortized cost.

## Depends on

- [Comparison trees](../algorithm-analysis-models/comparison-trees.md)

## Proof depends on

- [Comparison trees](../algorithm-analysis-models/comparison-trees.md)

## Sources

- D. Dor and U. Zwick, “Selecting the Median”, *SIAM Journal on Computing* 28(5) (1999), 1722–1758, [doi:10.1137/s0097539795288611](https://doi.org/10.1137/s0097539795288611) (main theorem, stated in Section 1).
