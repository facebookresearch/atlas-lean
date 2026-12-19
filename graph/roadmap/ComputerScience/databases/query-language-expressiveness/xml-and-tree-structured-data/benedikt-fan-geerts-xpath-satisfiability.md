# Benedikt-Fan-Geerts: XPath satisfiability in the presence of DTDs

Satisfiability of XPath queries over trees conforming to a DTD is NP-complete for the negation-free downward fragment, EXPTIME-complete once negation is allowed with all vertical axes, and undecidable when negation, upward axes and data-value equality are combined.

**Theorem (Benedikt, Fan and Geerts, 2008).** XML trees are finite ordered unranked trees whose nodes carry a label (element type) from a finite alphabet and, in the data-value fragments, an attribute value from an infinite domain compared only by equality. A DTD $D$ assigns to each element type a regular expression for the sequence of labels of the children and fixes a root type; a tree conforms to $D$ if its root has the root type and every node's children satisfy its content model. Queries are evaluated at the root, and $p(T)$ is the set of nodes reached. The *satisfiability problem* for a fragment $\mathcal X$ asks, given $p \in \mathcal X$ and a DTD $D$, whether some tree $T$ conforming to $D$ has $p(T) \ne \emptyset$. Write $\mathcal X(\ldots)$ for the fragment built from the listed features: child $\downarrow$, descendant $\downarrow^*$, parent $\uparrow$, ancestor $\uparrow^*$, union $\cup$, qualifiers $[\,]$, negation $\neg$ in qualifiers, and data-value equality and inequality tests $=$ in qualifiers. Then:

1. satisfiability of $\mathcal X(\downarrow, \downarrow^*, \cup, [\,])$ in the presence of DTDs is $\mathsf{NP}$-complete;
2. satisfiability of $\mathcal X(\downarrow, \downarrow^*, \uparrow, \uparrow^*, \cup, [\,], \neg)$ in the presence of DTDs is $\mathsf{EXPTIME}$-complete;
3. satisfiability of $\mathcal X(\downarrow, \downarrow^*, \uparrow, \uparrow^*, \cup, [\,], =, \neg)$ in the presence of DTDs is undecidable.

A satisfying tree need not have size polynomial in $\lvert p \rvert + \lvert D \rvert$: the DTD with rules $A_i \to A_{i+1} A_{i+1}$ for $i < m$ and $A_m \to \varepsilon$, with root type $A_0$, has a single conforming tree, of $2^{m+1} - 1$ nodes, and it satisfies the query $\downarrow$.

## Expansion

For item 1, a negation-free query is satisfiable iff some conforming tree contains an embedding of the query; one guesses a polynomial-size skeleton consisting of the nodes used by the embedding and, for each skeleton edge, the sequence of element types along the connecting path and the children sequences needed at skeleton nodes, and checks in polynomial time that each such local choice can be completed to a conforming subtree, the completability of an element type being a fixpoint computation on the DTD; the skeleton is a succinct representation of a witness whose actual size may be exponential, as in the example. $\mathsf{NP}$-hardness encodes SAT through the choices in disjunctive content models. For item 2, the query and the DTD are translated into an alternating tree automaton, or a fixpoint-free modal logic over trees with converse modalities, of polynomial size, whose emptiness is in $\mathsf{EXPTIME}$, with hardness from the corresponding logic. For item 3, negation and data-value comparisons with upward navigation can enforce that a conforming tree encodes a run of a two-counter machine, cells of consecutive configurations being linked by equal data values.

Key unstated prerequisites needed before this node is ready for formalization:

- DTDs, conformance and root-start semantics of the XPath fragments, including data-value tests.
- Succinct skeleton witnesses for negation-free queries and completability of element types under a DTD.
- Translations of XPath with negation into alternating tree automata, and the two-counter machine encoding for undecidability.

## Depends on

- [The complexity class NP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)
- [The class EXP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md)

## Proof depends on

- [Bottom-up finite tree automata](../../../../TheoryOfComputation/omega-automata-and-games/logic-and-tree-automata/bottom-up-finite-tree-automata.md)
- [The complexity class NP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)
- [The class EXP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md)

## Sources

- M. Benedikt, W. Fan and F. Geerts, "XPath satisfiability in the presence of DTDs", Journal of the ACM 55(2) (2008), Article 8, [doi:10.1145/1346330.1346333](https://doi.org/10.1145/1346330.1346333) (the complexity results for the positive fragment, for fragments with negation and all vertical axes, and Theorem 5.4 for undecidability with negation, upward axes and data values).
