# Kunen inconsistency

This node is still to be broken down. It covers Kunen's theorem that there is no nontrivial elementary embedding $j : V \to V$ of the universe into itself, the hard upper bound for the large cardinal axioms given by elementary embeddings $j : V \to M$, which assert ever stronger agreement between $M$ and $V$; its critical point would be a Reinhardt cardinal.

Because $j$ is a proper class and elementarity is a scheme, the statement needs a framework. Following Hamkins, Kirmayer and Perlmutter, work in von Neumann–Gödel–Bernays set theory with the axiom of choice, NGBC, where $j$ is a class; already NGB with the axiom of choice for sets suffices. Call a class $j : V \to V$ an elementary embedding if it is $\Delta_0$-elementary and cofinal (every set lies in $j(x)$ for some $x$), which by Gaifman's lemma gives full elementarity for every formula; it is nontrivial if it is not the identity. The targets are:

1. (Kunen inconsistency.) There is no nontrivial elementary embedding $j : V \to V$. With the conventions above this is a single theorem of NGBC; in ZFC alone it is the scheme that no formula, with parameters, defines such an embedding.
2. (A first-order form.) For every ordinal $\lambda$ there is no nontrivial elementary embedding $j : V_{\lambda+2} \to V_{\lambda+2}$, a statement about sets that is expressible and provable in ZFC, as Kanamori observes in the passage Hamkins, Kirmayer and Perlmutter quote.

The theorem uses the axiom of choice; Hamkins, Kirmayer and Perlmutter ask, as their Question 38, whether a nontrivial elementary embedding $j : V \to V$ is consistent with ZF without choice.

## Proof depends on

Its proof uses the inputs listed under Expansion.

## Expansion

A good expansion has pages for: the class-theoretic framework (NGBC, or ZFC with a class predicate for $j$) and the definition of an elementary embedding between transitive classes; Gaifman's lemma that a $\Delta_0$-elementary cofinal embedding from a model of ZF is fully elementary; the existence and properties of the critical point of a nontrivial elementary embedding of a model of ZFC (Hamkins–Kirmayer–Perlmutter, Lemma 4); the combinatorial input of a proof, such as the Erdős–Hajnal theorem on $\omega$-Jónsson functions $f : [\lambda]^\omega \to \lambda$, which Hamkins, Kirmayer and Perlmutter use to rule out embeddings of models of height $\lambda + 2$ (Lemma 36); and the theorem itself in each of the two forms above.

## Sources

- J. D. Hamkins, G. Kirmayer and N. L. Perlmutter, *Generalizations of the Kunen inconsistency*, arXiv:1106.1951v2 (2012), <https://arxiv.org/abs/1106.1951>: the introduction and Theorem 1; Section 1, the metamathematical discussion, footnote 1 (the first-order form for $V_{\lambda+2}$), Lemma 2 (Gaifman) and Lemma 4; Section 6, the Erdős–Hajnal theorem and Lemma 36; Section 7, Question 38 (the case without choice). The theorem is from K. Kunen, *Elementary embeddings and infinitary combinatorics*, J. Symbolic Logic 36 (1971), 407–413, as cited there.
