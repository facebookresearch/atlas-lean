# Gusfield-Stoye linear-time tandem repeat representation

All tandem repeats of a string, whose occurrences can be quadratic in number, fall into only linearly many types, and these can be found and represented on the suffix tree in linear time, after which all occurrences are listed in time proportional to their number.

Let $w$ be a string of length $n$ over a constant-size alphabet. A tandem repeat occurrence is a pair $(i,\alpha)$ with $w[i..i+2\lvert\alpha\rvert-1]=\alpha\alpha$; its type is the word $\alpha\alpha$. The vocabulary $V(w)$ is the set of types of tandem repeats occurring in $w$.

**Theorem (Gusfield–Stoye, 2004).** Under the hypotheses above, $\lvert V(w)\rvert=O(n)$, and the suffix tree of $w$ can be decorated with the end points of all types in $V(w)$ in time

$$
O(n),
$$

after which all occurrences of tandem repeats can be enumerated in time linear in their number. The algorithm uses a leftmost-covering set of occurrences derived from the Lempel–Ziv decomposition of $w$.

## Depends on

- [Suffix trees in linear time through suffix arrays](../../../../ComputerScience/data-structures/tries-and-integer-dictionaries/suffix-tree/linear-time-suffix-tree-construction.md)

## Proof depends on

- [Suffix trees in linear time through suffix arrays](../../../../ComputerScience/data-structures/tries-and-integer-dictionaries/suffix-tree/linear-time-suffix-tree-construction.md)
- [Lempel-Ziv complexity is O(n / log n)](../../../../ComputerScience/string-algorithms/lempel-ziv-parsings/lempel-ziv-complexity-bound.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Tandem repeat types and the O(n) bound on distinct types.
2. Leftmost covering set via Lempel-Ziv decomposition and suffix trees.
3. Linear-time decoration of the suffix tree and output-sensitive enumeration.

## Sources

- [D. Gusfield and J. Stoye, *Linear time algorithms for finding and representing all the tandem repeats in a string*, Journal of Computer and System Sciences (2004)](https://doi.org/10.1016/j.jcss.2004.03.004)
