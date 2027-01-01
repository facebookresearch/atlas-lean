# Miller–Reif: parallel tree contraction

Miller and Reif showed that a rooted tree with $n$ nodes can be contracted to its root by $O(\log n)$ rounds of RAKE, which removes leaves, and a COMPRESS step that splices out selected nonadjacent unary nodes; in the randomized version the two steps together remove a constant fraction of the non-root nodes in expectation, giving $O(\log n)$-time PRAM algorithms for tree contraction and expression evaluation.

**Theorem (Miller and Reif, 1985).** Let $T$ be a rooted tree with $n \ge 1$ nodes. Call a non-root node with exactly one child *unary*. A round consists of RAKE, which deletes every leaf other than the root (a one-node tree is left unchanged), followed by COMPRESS, in which a set of unary nodes, no two of them in a parent–child relation, is spliced out (each selected node is deleted and its child becomes a child of its parent). In the randomized COMPRESS, every unary node flips an independent fair coin, and a unary node $v$ is spliced out exactly when its coin shows heads and its parent is a unary node whose coin shows tails; the root is never deleted. (a) With randomized COMPRESS, the expected number of nodes other than the root decreases by at least a constant factor in every round, so $T$ is reduced to its root within $O(\log n)$ rounds with probability at least $1 - n^{-c}$ for every fixed $c > 0$ (with the constant depending on $c$). (b) The source gives a deterministic PRAM implementation of tree contraction running in $O(\log n)$ time with $O(n)$ processors, using a deterministic selection of the nodes to splice in place of the coin flips, and a randomized implementation running in $O(\log n)$ time with $O(n/\log n)$ processors. (c) As an application, an expression tree with $n$ nodes over a commutative semiring $(K, +, \cdot, 0, 1)$, with constants at the leaves and binary operations $+$ or $\cdot$ at the internal nodes, can be evaluated in $O(\log n)$ time with $O(n)$ processors.

## Expansion

Progress needs more than an arbitrary independent set of unary nodes: an empty selection is always independent, and on a path RAKE alone removes only one node per round. The randomized rule splices a unary node with probability $1/4$ whenever its parent is unary, and no two spliced nodes are adjacent, so the parent of every spliced node survives the round. A counting argument comparing the numbers of leaves, of unary nodes and of nodes with at least two children (the latter are fewer than the leaves) shows that RAKE together with this COMPRESS removes, in expectation, at least a fixed constant fraction of the non-root nodes; Markov's inequality applied to the expected number of surviving non-root nodes after $O(\log n)$ rounds gives the high-probability bound. The deterministic version of the source replaces the coins by a deterministic choice that still removes a constant fraction of the nodes of long chains, which is where the deterministic selection technique on linked lists is needed; positions along arbitrary linked chains are not available in constant time and are not assumed.

For evaluation (part (c)), each node $v$ carries a function $f_v(x) = a_v x + b_v$ with $a_v, b_v \in K$, initially the identity, meaning that the value passed to the parent is $f_v$ of the value computed at $v$. Such functions are closed under composition, $(a x + b) \circ (a' x + b') = a a' x + (a b' + b)$, which uses associativity and distributivity of the semiring. Raking a leaf child $\ell$ of a node $u$ labelled $\circ \in \{+, \cdot\}$ with another child $w$ replaces the function of $u$ by the identity, so that $f_u$ is not applied twice, and that of $w$ by $x \mapsto f_u(f_\ell(\text{value of } \ell) \circ f_w(x))$, which is again of the form $a x + b$ because $c + y$ and $c \cdot y = y \cdot c$ are affine in $y$ (this uses commutativity of $\cdot$). If both children are leaves, evaluate their operation and apply the parent transform exactly once. Splicing out a unary node composes its function with that of its child.

Key unstated prerequisites needed before this node is ready for formalization:

- The PRAM model, list ranking by pointer jumping, and deterministic selection on linked lists (deterministic coin tossing).
- The counting lemma: in a rooted tree, nodes with at least two children are fewer than the leaves, and one round of RAKE and randomized COMPRESS removes a constant fraction of the non-root nodes in expectation.
- Closure of affine maps $x \mapsto a x + b$ over a commutative semiring under composition and under partial evaluation at a raked leaf.
- The source's deterministic and randomized PRAM implementations and their processor counts.

## Depends on

- [PRAM program step](../pram-steps-memory-access-legality-and-pointer-ju/pram-prog.md)

## Proof depends on

- [PRAM program step](../pram-steps-memory-access-legality-and-pointer-ju/pram-prog.md)
- [List ranking by pointer jumping](../list-ranking-by-pointer-jumping/list-ranks.md)
- [A Cole–Vishkin step keeps the coloring proper](../cole-vishkin-deterministic-coin-tossing/cv-color-proper.md)

## Sources

- G. L. Miller and J. H. Reif, “Parallel tree contraction and its application”, *Proceedings of the 26th Annual Symposium on Foundations of Computer Science (FOCS 1985)* (1985), 478–489, [doi:10.1109/sfcs.1985.43](https://doi.org/10.1109/sfcs.1985.43) (main results: RAKE and COMPRESS, the randomized and deterministic tree contraction algorithms and their PRAM bounds, and the evaluation of arithmetic expressions).
