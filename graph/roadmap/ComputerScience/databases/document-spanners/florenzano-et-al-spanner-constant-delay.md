# Florenzano-Riveros-Ugarte-Vansummeren-Vrgoc: constant-delay enumeration for regular spanners

The outputs of a regular document spanner given by a deterministic sequential extended variable-set automaton can be enumerated with output-linear delay after preprocessing linear in the document, and other representations of regular spanners reduce to this case.

**Theorem (Florenzano, Riveros, Ugarte, Vansummeren and Vrgoč, 2020).** An *extended variable-set automaton* (eVA) with variables $V$ has transitions of two kinds: letter transitions $q \xrightarrow{a} q'$ with $a \in \Sigma$, and marker transitions $q \xrightarrow{S} q'$ with $S$ a nonempty set of markers $x \vdash$ and $\dashv x$ for $x \in V$; a run alternates marker transitions (at most one between consecutive letters) and letter transitions. The eVA is *deterministic* if for every state $q$ and every letter $a$, and for every state $q$ and every nonempty marker set $S$, there is at most one transition from $q$ labelled $a$, respectively $S$. A run is *valid* if each variable is opened at most once, closed at most once, and closed only after being opened and opened only if eventually closed; the run then defines a *mapping* assigning spans to the variables it opens, possibly a partial mapping. The eVA is *sequential* if every accepting run is valid. For a deterministic sequential eVA $A$ and a document $d$, let $\llbracket A \rrbracket(d)$ be the set of mappings of accepting runs on $d$. Then $\llbracket A \rrbracket(d)$ can be enumerated without repetition after preprocessing in time $O(\lvert A \rvert \cdot (\lvert d \rvert + 1))$, with *output-linear delay*: the time to the first output, between consecutive outputs, and from the last output to the end of the enumeration (or from the end of preprocessing to the end when there is no output) is $O(\lvert \mu \rvert + 1)$, where $\mu$ is the next output mapping. Spanners given by general vset-automata, regex formulas or expressions of the regular spanner algebra (union, projection and natural join, without string-equality selection) are translated into deterministic sequential eVAs, at a cost independent of the document but possibly exponential in the size of the spanner, so the same enumeration with preprocessing linear in the document applies.

## Expansion

The preprocessing runs the deterministic automaton over the document while building a directed acyclic graph of partial runs, in which each node records a set of markers at a position and partial runs reaching the same state at the same position are shared; acceptance marks the outputs. Enumeration traverses this structure depth-first; determinism ensures that distinct paths yield distinct mappings, and pruning nodes that cannot reach an accepting configuration ensures that no dead ends are explored, which gives output-linear delay with an additive constant for empty documents and empty mappings. String-equality selection is not covered, since core spanners are not regular.

Key unstated prerequisites needed before this node is ready for formalization:

- Extended variable-set automata, sequentiality and determinism.
- The DAG of partial runs built during preprocessing and its duplicate-free traversal.
- Translations of vset-automata, regex formulas and spanner algebra expressions into deterministic sequential eVAs.

## Depends on

- [Core spanners](../query-language-expressiveness/document-spanners/core-spanners.md)
- [Enumeration with linear preprocessing and constant delay](../tractable-conjunctive-queries/enumeration-and-dynamic-evaluation/enumeration-with-linear-preprocessing-and-constant-delay.md)
- [Fagin-Kimelfeld-Reiss-Vansummeren: regular spanners equal variable-set automata](fkrv-regular-spanners-vset-automata.md)

## Proof depends on

- [Core spanners](../query-language-expressiveness/document-spanners/core-spanners.md)
- [Enumeration with linear preprocessing and constant delay](../tractable-conjunctive-queries/enumeration-and-dynamic-evaluation/enumeration-with-linear-preprocessing-and-constant-delay.md)
- [Fagin-Kimelfeld-Reiss-Vansummeren: regular spanners equal variable-set automata](fkrv-regular-spanners-vset-automata.md)

## Sources

- F. Florenzano, C. Riveros, M. Ugarte, S. Vansummeren and D. Vrgoč, "Efficient enumeration algorithms for regular document spanners", ACM Transactions on Database Systems 45(1) (2020), Article 3, [doi:10.1145/3351451](https://doi.org/10.1145/3351451) (the output-linear delay enumeration algorithm after linear preprocessing for deterministic sequential eVAs and its extensions to other representations, stated in the abstract).
