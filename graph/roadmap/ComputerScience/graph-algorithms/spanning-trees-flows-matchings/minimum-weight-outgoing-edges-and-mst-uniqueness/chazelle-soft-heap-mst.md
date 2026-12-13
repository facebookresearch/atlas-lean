# Chazelle's theorem: deterministic $O(m \alpha(m, n))$ minimum spanning tree via soft heaps

In the pointer-machine comparison model, minimum spanning trees can be computed deterministically in time $O(m \,\alpha(m, n))$, where $\alpha$ is the functional inverse of Ackermann's function.

**Theorem (Chazelle, 2000).** Given a connected undirected weighted graph $G = (V, E, w)$ with $n$ vertices and $m$ edges in the comparison model, there is a deterministic algorithm computing a minimum spanning tree of $G$ in time

$$
O\!\left(m \,\alpha(m, n)\right),
$$

where $\alpha(m, n) = \min\{k \ge 1 : A(k, \lfloor m/n \rfloor) \ge \log_2 n\}$ is the two-argument functional inverse of Ackermann's function (extending the one-argument $\alpha(n)$ in `inverse-ackermann-function.md`).

## Depends on

- [Minimum spanning trees via graphs on the whole vertex set](is-minimum-spanning-tree-iff.md)
- [Inverse Ackermann function](../../../computational-geometry/davenport-schinzel-sequences/inverse-ackermann-function.md)

## Proof depends on

- [The blue rule: adding an MOE preserves extendability to an MST](blue-rule.md)

## Expansion

Formalize Chazelle's soft heap data structure as its own prerequisite module (a priority queue with error parameter $\varepsilon \in (0, 1/2]$ supporting `insert` in $O(\log(1/\varepsilon))$ amortized time and `meld`, `delete`, `findmin` in $O(1)$ amortized time while corrupting at most $\varepsilon N$ keys after $N$ insertions). Build Chazelle's deterministic Borůvka-style MST algorithm: construct approximate minimum spanning subtrees using a soft heap with constant error rate $\varepsilon$, track corrupted edges as a small candidate pool whose contractions shrink the graph hierarchically across $O(\alpha(m, n))$ levels of a recursion tree, and verify the total comparison count $O(m \,\alpha(m, n))$.

## Sources

- B. Chazelle, "A minimum spanning tree algorithm with inverse-Ackermann type complexity", *Journal of the ACM* 47(6) (2000), 1028–1047.
- B. Chazelle, "The soft heap: an approximate priority queue with optimal error rate", *Journal of the ACM* 47(6) (2000), 1012–1027.
