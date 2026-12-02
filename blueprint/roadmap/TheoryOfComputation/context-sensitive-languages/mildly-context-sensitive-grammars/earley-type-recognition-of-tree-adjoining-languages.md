# Earley-type recognition of tree-adjoining languages in O(n⁶) time

Tree-adjoining languages, though not context-free, keep polynomial-time recognition. An Earley-style chart recognizer that tracks four input positions per item decides membership in sixth-power time.

**Theorem.** Let $G = (\Sigma, NT, I, A, S)$ be a tree-adjoining grammar with adjoining constraints. Let $N$ be the maximum number of nodes in an elementary tree. There is a recognizer that decides, for an input word of length $n$, whether it belongs to $L(G)$, in worst-case time

$$O\big(|A| \cdot |A \cup I| \cdot N \cdot n^{6}\big)$$

and space $O\big(|A \cup I| \cdot N \cdot n^{4}\big)$. On unambiguous tree-adjoining grammars the same recognizer runs in time $O\big(|A| \cdot |A \cup I| \cdot N \cdot n^{4}\big)$. Adding pointers to the items turns the recognizer into a parser.

The $n^6$ factor comes from the adjoining step. Its items record, for a dotted node, the input positions $i, j$ spanned to the left of the foot and $k, l$ to the right. Combining an auxiliary-tree item with an item for the node where it adjoins ranges over six indices $i, j, k, l, m, n$. The bound matches the earlier CKY-type recognizer for tree-adjoining grammars.

## Depends on

- [Tree-adjoining grammar](tree-adjoining-grammar.md)

## Proof depends on

- [Tree-adjoining grammar](tree-adjoining-grammar.md)

## Expansion

Proof outline: (1) Items are dotted elementary-tree nodes with four input indices and a flag, giving O(|A∪I| N n^4) items, which bounds the space. (2) Each inference rule (predict, scan, complete, adjoin, substitution variants) is applied to pairs of items. Only Adjoin combines items sharing up to six indices, so it is invoked at most |A||A∪I| N n^6 times. (3) Soundness and completeness of the item set with respect to derivations, by induction on derivation and item construction. The source asserts this step and refers to the CKY-type algorithm; the induction should be written out.

## Sources

- A. K. Joshi and Y. Schabes, "Tree-adjoining grammars", in G. Rozenberg and A. Salomaa (eds.), *Handbook of Formal Languages*, Vol. 3: *Beyond Words*, Springer, 1997, 69–123, [doi:10.1007/978-3-642-59126-6_2](https://doi.org/10.1007/978-3-642-59126-6_2). Section 10 (Earley-type parser for TAGs): Section 10.2 (the algorithm), Section 10.5 (complexity: O(|A||A∪I|N n⁶) time, O(|A∪I|N n⁴) space, O(|A||A∪I|N n⁴) for unambiguous grammars), Section 10.6 (the parser).
