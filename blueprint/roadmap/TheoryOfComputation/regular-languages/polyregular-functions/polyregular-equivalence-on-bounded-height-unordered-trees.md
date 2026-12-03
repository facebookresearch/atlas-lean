# Equivalence of polyregular functions on unordered trees of bounded height is decidable

Two polyregular functions on nested multisets may describe the same output tree in different orders. For unordered trees of bounded height, there is an algorithm to decide whether the two functions produce isomorphic outputs on every input.

*Multiset types* are built from finite sets by products, coproducts and the finite-multiset constructor $\mathsf{M}$, where $\mathsf{M}X$ is the set of finite multisets of elements of $X$. A value of a multiset type is a nested multiset, which is an unordered tree whose height is bounded by the nesting depth of $\mathsf{M}$; each multiset type is viewed as a class of relational structures. A *first-order interpretation* between classes of structures has finitely many components, each with a dimension $k_i \in \{0, 1, \dots\}$ and a first-order universe formula with $k_i$ free variables, the output universe being the disjoint union over components of the tuples satisfying the universe formula, and output relations defined by first-order formulas on concatenated tuples. These interpretations are injective: no quotient by a definable equivalence is taken. Polyregular functions between multiset types are the first-order interpretations between them; on these structures first-order logic and monadic second-order logic have the same expressive power.

A *derivable* function between multiset types is built from the prime functions of Bojańczyk and Klin’s Definition 4.1 by pairing, copairing, mapping a function over a multiset, and composition. The primes are multiset union, adjoining an element, all ways of choosing an occurrence and pairing it with the remainder, extracting the element of a singleton (with a separate value for a non-singleton), the empty multiset, identities, projections, coprojections, and distribution of product over coproduct.

The graph case concerns finite undirected graphs without parallel edges, represented by their vertices and their binary edge relation. In Definition 7.1 of Bojańczyk and Klin, an edgeless graph has depth at most $1$. For any graph with an edge and any $k>1$, its depth is at most $k$ **if and only if** some vertex can be removed so that every remaining connected component has depth at most $k-1$. The vertex is chosen for the whole graph, even when the graph is disconnected. For example, deleting one vertex from two disjoint edges leaves an edge, so the graph does not meet the bound $2$; it does meet the bound $3$.

**Theorem (Bojańczyk and Klin).**

1. A function between multiset types is a first-order interpretation if and only if it is derivable in a calculus of prime functions (such as multiset union $\mathsf{M}\mathsf{M}\Sigma \to \mathsf{M}\Sigma$) and combinators (such as sequential composition), and the translation is effective in both directions.
2. Given two polyregular functions $f, g \colon \Sigma \to \Gamma$ between multiset types, as first-order interpretations or as derivations, it is decidable whether $f(x)$ and $g(x)$ are isomorphic for every input $x$.
3. Given positive integer bounds $k,\ell$ and two first-order interpretations from graphs of tree-depth at most $k$ to graphs of tree-depth at most $\ell$, it is decidable whether they produce isomorphic outputs on every input.

**Remarks.** The algorithm for item 2 eliminates quantifiers and reduces to quantifier-free tree-to-tree interpretations, for which equivalence is decided using trees with edge weights in the polynomial ring $\mathbb{Z}[X]$; the reduction is non-elementary. The product $\mathsf{M}\Sigma \times \mathsf{M}\Gamma \to \mathsf{M}(\Sigma \times \Gamma)$, with output of size $n \cdot m$, shows these functions can have polynomial output size. Equivalence here means isomorphism of outputs, which is non-trivial because unordered trees and graphs have automorphisms.

## Depends on

None.

## Proof depends on

None.

## Expansion

Needs definition pages for multiset types as classes of structures, for injective first-order interpretations with components, for the prime functions and four combinators of Definition 4.1, and for tree-depth (Definition 7.1 of the source). Items 1, 2 and 3 are three results and should become three pages; the proof of item 2 splits into the quantifier-free case (Theorem 5.1) and the quantifier elimination of Section 6.

## Sources

- M. Bojańczyk and B. Klin, "Polyregular functions on unordered trees of bounded height", *Proceedings of the ACM on Programming Languages* 8 (POPL), 2024, 1326–1351, [doi:10.1145/3632887](https://doi.org/10.1145/3632887); read in the authors' version [arXiv:2311.04180v1](https://arxiv.org/abs/2311.04180v1), whose numbering is cited here: Section 1 (the product example and equivalence as isomorphism of outputs), Section 2 (multiset types), Section 3, Definition 3.1 and Remark 3.2 (injective first-order interpretations with components), Section 4, Definition 4.1 and Theorem 4.4 (derivable functions equal first-order interpretations), Section 6, Theorem 6.1 (decidable equivalence; non-elementary reduction), and Section 7, Definition 7.1 and Theorem 7.2 (bounded tree-depth).
