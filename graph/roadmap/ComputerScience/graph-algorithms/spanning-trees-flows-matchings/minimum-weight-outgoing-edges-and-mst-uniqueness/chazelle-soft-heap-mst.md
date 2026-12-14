# Chazelle's theorem: deterministic $O(m \alpha(m, n))$ minimum spanning tree via soft heaps

In the pointer-machine comparison model, minimum spanning trees can be computed deterministically in time $O(m \,\alpha(m, n))$, where $\alpha$ is the functional inverse of Ackermann's function.

**Theorem (Chazelle, 2000).** Given a connected undirected weighted graph $G = (V, E, w)$ with $n$ vertices and $m$ edges in the comparison model, there is a deterministic algorithm computing a minimum spanning tree of $G$ in time

$$
O\!\left(m \,\alpha(m, n)\right),
$$

where $\alpha(m, n) = \min\{i \ge 1 : A(i, \lfloor m/n \rfloor) > \log_2 n\}$ is the [inverse Ackermann function of Tarjan and van Leeuwen](../../../data-structures/disjoint-sets-and-dynamic-trees/disjoint-set-data-structure/inverse-ackermann-tv-l.md), defined from [Tarjan–van Leeuwen's Ackermann function](../../../data-structures/disjoint-sets-and-dynamic-trees/disjoint-set-data-structure/ackermann-tv-l.md) $A$ (Chazelle uses an equivalent two-argument variant $\alpha(m, n) = \min\{i \ge 1 : A(i, 4\lceil m/n \rceil) > \log_2 n\}$, which differs by at most an additive constant per Tarjan and van Leeuwen, 1984, §1, Remarks 1–3, leaving $O(m\,\alpha(m, n))$ unchanged).

## Depends on

- [Minimum spanning trees via graphs on the whole vertex set](is-minimum-spanning-tree-iff.md)
- [Inverse Ackermann function of Tarjan and van Leeuwen](../../../data-structures/disjoint-sets-and-dynamic-trees/disjoint-set-data-structure/inverse-ackermann-tv-l.md)

## Proof depends on

- [The blue rule: adding an MOE preserves extendability to an MST](blue-rule.md)

## Expansion

Formalize Chazelle's soft heap data structure as its own prerequisite module (a priority queue with error parameter $\varepsilon \in (0, 1/2]$ supporting `insert` in $O(\log(1/\varepsilon))$ amortized time and `meld`, `delete`, `findmin` in $O(1)$ amortized time while corrupting at most $\varepsilon N$ keys after $N$ insertions). Build Chazelle's deterministic Borůvka-style MST algorithm: construct approximate minimum spanning subtrees using a soft heap with constant error rate $\varepsilon$, track corrupted edges as a small candidate pool whose contractions shrink the graph hierarchically across $O(\alpha(m, n))$ levels of a recursion tree, and verify the total comparison count $O(m \,\alpha(m, n))$.

## Sources

- B. Chazelle, "A minimum spanning tree algorithm with inverse-Ackermann type complexity", *Journal of the ACM* 47(6) (2000), 1028–1047.
- B. Chazelle, "The soft heap: an approximate priority queue with optimal error rate", *Journal of the ACM* 47(6) (2000), 1012–1027.
- R. E. Tarjan and J. van Leeuwen, "Worst-case analysis of set union algorithms", *Journal of the ACM* 31(2) (1984), 245–281, §1 (Remarks 1–3).
