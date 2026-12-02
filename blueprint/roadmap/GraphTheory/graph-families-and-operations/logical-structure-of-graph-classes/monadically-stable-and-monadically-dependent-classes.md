# Stable, dependent, monadically stable and monadically dependent classes

Stability and dependence (NIP) are the central dividing lines of model theory; their monadic versions, which must survive arbitrary vertex colourings, have become the dividing lines of structural graph theory for dense graphs.

Let $\mathcal{C}$ be a class of structures over a signature. A first-order formula $\varphi(\bar x; \bar y)$, with its free variables split into two tuples, is *stable* in $\mathcal{C}$ if there is $k \in \mathbb{N}$ such that no $M \in \mathcal{C}$ contains tuples $\bar a_1, \dots, \bar a_k$ and $\bar b_1, \dots, \bar b_k$ with $M \models \varphi(\bar a_i; \bar b_j)$ if and only if $i < j$, for all $1 \le i, j \le k$ (the order property of length $k$). It is *dependent*, or NIP, in $\mathcal{C}$ if there is $k$ such that no $M \in \mathcal{C}$ contains tuples $\bar a_1, \dots, \bar a_k$ and $\bar b_J$ for $J \subseteq \{1, \dots, k\}$ with $M \models \varphi(\bar a_i; \bar b_J)$ if and only if $i \in J$ (the independence property of length $k$). Every stable formula is dependent. The class $\mathcal{C}$ is *stable*, respectively *dependent*, if every formula is stable, respectively dependent, in $\mathcal{C}$.

A *unary expansion* of $\mathcal{C}$ is a class $\widehat{\mathcal{C}}$ of structures over a signature extended by unary relation symbols and constant symbols, each member of which becomes a member of $\mathcal{C}$ when the new symbols are forgotten. The class $\mathcal{C}$ is *monadically stable* if every unary expansion of it is stable, and *monadically dependent* (monadically NIP) if every unary expansion of it is dependent. A monadically stable class is stable, and a monadically dependent class is dependent.

**Background remarks (not part of the definition).**

- For graph classes these notions are also phrased through [first-order transductions](first-order-transduction-of-graph-classes.md): Toruńczyk and Dreier, Mählmann and Toruńczyk call a graph class monadically dependent when it does not transduce the class of all graphs, and monadically stable when it does not transduce the class of all half-graphs; the latter paper notes that in classical model theory these classes are equivalently defined as the classes that remain stable, respectively dependent, under unary expansions. Pages in this chapter that use the transduction phrasing say so.
- For hereditary classes of structures, monadic stability coincides with stability, and monadic dependence with dependence; this is a result of Braunfeld and Laskowski.
- For graph classes that exclude a fixed biclique as a subgraph, monadic stability and monadic dependence are both equivalent to nowhere density; this follows from results of Adler and Adler and of Dvořák.
- The class of all complete graphs is stable but not nowhere dense. A graph class has a stable edge relation, that is, the single formula $E(x; y)$ is stable in it, exactly when it excludes some half-graph as a semi-induced subgraph. The class of half-graphs is not stable, since $E(x; y)$ has the order property on it, and so it is not monadically stable.

## Depends on

- [First-order transductions of graph classes](first-order-transduction-of-graph-classes.md)

## Proof depends on

None.

## Expansion

The coincidence of dependence and monadic dependence for hereditary classes, the weakly sparse equivalence and the stable-edge-relation characterization by half-graphs are results and need pages of their own with their settling sources; the primary article of Braunfeld and Laskowski was not opened for this page, and the hereditary remark rests on the account in the ICALP 2023 paper. A page relating the model-theoretic and the transduction-based formulations for graph classes would remove the need to state both.

## Sources

- J. Gajarský, N. Mählmann, R. McCarty, P. Ohlmann, M. Pilipczuk, W. Przybyszewski, S. Siebertz, M. Sokołowski and S. Toruńczyk, "Flipper games for monadically stable graph classes", ICALP 2023, LIPIcs 261, 128:1–128:16, [doi:10.4230/LIPIcs.ICALP.2023.128](https://doi.org/10.4230/LIPIcs.ICALP.2023.128), open access ([PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol261-icalp2023/LIPIcs.ICALP.2023.128/LIPIcs.ICALP.2023.128.pdf)): Section 1, p. 128:2 (for hereditary classes monadic stability coincides with stability and monadic dependence with dependence, by Braunfeld and Laskowski) and p. 128:3 (for classes excluding a fixed biclique, monadic stability and monadic dependence are both equivalent to nowhere denseness, by Adler and Adler and by Dvořák); Section 2, paragraph "Stability and dependence" (formal definitions of stable and dependent formulas and classes, ladders and the stable edge relation, unary expansions, monadically stable and monadically dependent classes).
- S. Toruńczyk, "Flip-width: Cops and Robber on dense graphs", FOCS 2023, 663–700, [doi:10.1109/FOCS57990.2023.00045](https://doi.org/10.1109/FOCS57990.2023.00045); read in the full version [arXiv:2302.00352v3](https://arxiv.org/abs/2302.00352v3) (22 March 2024, [PDF](https://arxiv.org/pdf/2302.00352v3) and TeX source), whose numbering is cited here: Section 3.4, paragraph "Dependence" (the remark on hereditary classes, citing Braunfeld and Laskowski), Section 10.1, Definition 10.3 and the paragraphs after it (monadic dependence and monadic stability through transductions; half-graphs) and Fact 10.4.
- J. Dreier, N. Mählmann and S. Toruńczyk, "Flip-breakability: a combinatorial dichotomy for monadically dependent graph classes", STOC 2024, 1550–1560, [doi:10.1145/3618260.3649739](https://doi.org/10.1145/3618260.3649739), published under CC BY 4.0; read in the open copy of the published version in the [TU Wien repository](https://repositum.tuwien.at/handle/20.500.12708/208531), whose numbering is cited first, and in the full version [arXiv:2403.15201v2](https://arxiv.org/abs/2403.15201v2) ([PDF](https://arxiv.org/pdf/2403.15201v2), [HTML](https://arxiv.org/html/2403.15201v2)): Section 1, paragraphs on monadic stability and monadic dependence and footnote 3 (published version, p. 1551).
- H. Adler and I. Adler, "Interpreting nowhere dense graph classes as a classical notion of model theory", *European Journal of Combinatorics* 36, 2014, 322–330, [doi:10.1016/j.ejc.2013.06.048](https://doi.org/10.1016/j.ejc.2013.06.048); read in the accepted version ([open copy](https://eprints.whiterose.ac.uk/101104/)), whose numbering is cited here: Section 3 (order property and stable classes) and the discussion after Theorem 9 (complete graphs are stable but not nowhere dense).
