# Stable, dependent, monadically stable and monadically dependent classes

Stability and dependence (NIP) are the central dividing lines of model theory; their monadic versions, which must survive arbitrary vertex colourings, have become the dividing lines of structural graph theory for dense graphs.

Let $\mathcal{C}$ be a class of structures over a signature. A first-order formula $\varphi(\bar x; \bar y)$, with its free variables split into two tuples, is *stable* in $\mathcal{C}$ if there is $k \in \mathbb{N}$ such that no $M \in \mathcal{C}$ contains tuples $\bar a_1, \dots, \bar a_k$ and $\bar b_1, \dots, \bar b_k$ with $M \models \varphi(\bar a_i; \bar b_j)$ if and only if $i < j$, for all $1 \le i, j \le k$ (the order property of length $k$). It is *dependent*, or NIP, in $\mathcal{C}$ if there is $k$ such that no $M \in \mathcal{C}$ contains tuples $\bar a_1, \dots, \bar a_k$ and $\bar b_J$ for $J \subseteq \{1, \dots, k\}$ with $M \models \varphi(\bar a_i; \bar b_J)$ if and only if $i \in J$ (the independence property of length $k$). Every stable formula is dependent. The class $\mathcal{C}$ is *stable*, respectively *dependent*, if every formula is stable, respectively dependent, in $\mathcal{C}$.

A *unary expansion* of $\mathcal{C}$ is a class $\widehat{\mathcal{C}}$ of structures over a signature extended by unary relation symbols and constant symbols, each member of which becomes a member of $\mathcal{C}$ when the new symbols are forgotten. The class $\mathcal{C}$ is *monadically stable* if every unary expansion of it is stable, and *monadically dependent* (monadically NIP) if every unary expansion of it is dependent. A monadically stable class is stable, and a monadically dependent class is dependent.

For graph classes, papers on dense graph classes also phrase these notions through [first-order transductions](first-order-transduction-of-graph-classes.md): Toruńczyk takes a graph class to be monadically dependent when it does not transduce the class of all graphs, and monadically stable when it does not transduce the class of all half-graphs; the dichotomy theorems for these classes are stated with the transduction phrasing for dependence.

Boundaries: the class of all complete graphs is stable but has unbounded density; a graph class has a stable edge relation exactly when it excludes some half-graph as a semi-induced subgraph, which is much weaker than monadic stability. The class of half-graphs itself is not monadically stable. For hereditary graph classes, dependence and monadic dependence coincide, a result of Braunfeld and Laskowski.

## Depends on

- [First-order transductions of graph classes](first-order-transduction-of-graph-classes.md)

## Proof depends on

None.

## Expansion

The equality of dependence and monadic dependence for hereditary classes and the stable-edge-relation characterization by half-graphs are results and need pages of their own with their settling sources. A page relating the model-theoretic and the transduction-based formulations for graph classes would remove the need to state both.

## Sources

- J. Gajarský, N. Mählmann, R. McCarty, P. Ohlmann, M. Pilipczuk, W. Przybyszewski, S. Siebertz, M. Sokołowski and S. Toruńczyk, "Flipper games for monadically stable graph classes", ICALP 2023, LIPIcs 261, 128:1–128:16, [doi:10.4230/LIPIcs.ICALP.2023.128](https://doi.org/10.4230/LIPIcs.ICALP.2023.128): Section 1 (unary expansions and the model-theoretic formulation of monadic stability and monadic dependence) and Section 2, paragraph "Stability and dependence" (formal definitions of stable and dependent formulas and classes, ladders, unary expansions, monadically stable and monadically dependent classes).
- S. Toruńczyk, "Flip-width: Cops and Robber on dense graphs", FOCS 2023, 663–700, [doi:10.1109/FOCS57990.2023.00045](https://doi.org/10.1109/FOCS57990.2023.00045); read in the full version [arXiv:2302.00352v3](https://arxiv.org/abs/2302.00352v3), whose numbering is cited here: Section 3.4, paragraph "Dependence" (VC-dimension formulation and the remark on hereditary classes, citing Braunfeld and Laskowski) and Section 10.1, Definition 10.3 and following paragraphs (monadic dependence and monadic stability through transductions; half-graphs).
- H. Adler and I. Adler, "Interpreting nowhere dense graph classes as a classical notion of model theory", *European Journal of Combinatorics* 36, 2014, 322–330, [doi:10.1016/j.ejc.2013.06.048](https://doi.org/10.1016/j.ejc.2013.06.048); read in the accepted version ([open copy](https://eprints.whiterose.ac.uk/101104/)), whose numbering is cited here: Section 3 (order property and stable classes) and the discussion after Theorem 9 (complete graphs are stable but not nowhere dense).
