# Adler–Adler: a monotone graph class is nowhere dense iff stable iff dependent

Nowhere density, the notion of sparsity of Nešetřil and Ossona de Mendez, coincides for subgraph-closed classes with the classical model-theoretic notions of stability and dependence.

For $r \ge 0$ and $m \ge 1$ let $K_m^r$ be the graph obtained from the complete graph $K_m$ by subdividing each edge exactly $r$ times. A graph class $\mathcal{C}$ is *superflat* if for every $r$ there is $m$ such that no graph in $\mathcal{C}$ contains $K_m^r$ as a subgraph; superflat classes are exactly the *nowhere dense* classes, those in which for every $r$ the sizes of complete graphs occurring as depth-$r$ minors (equivalently, as depth-$r$ topological minors) are bounded. A class of structures is *monotone* if it is closed under isomorphism and under non-induced substructures (preimages under injective homomorphisms).

**Theorem (Adler and Adler).** Let $\mathcal{C}$ be a monotone class of coloured digraphs, that is, structures over a fixed finite signature of relation symbols of arity at most two, and let $\overline{\mathcal{C}}$ be the class of their underlying undirected graphs. The following are equivalent: $\mathcal{C}$ is nowhere dense; $\mathcal{C}$ is superflat; $\mathcal{C}$ is [stable](monadically-stable-and-monadically-dependent-classes.md); $\overline{\mathcal{C}}$ is stable; $\mathcal{C}$ is dependent; $\overline{\mathcal{C}}$ is dependent. In particular, a subgraph-closed class of graphs is nowhere dense if and only if it is stable, if and only if it is dependent.

**Background remarks (not part of the statement).**

- Monotonicity is essential: the class of all complete graphs is stable but not nowhere dense, and linear orders can be coded in a dependent but unstable class of graphs. Relational signatures are essential too: the class of linear orders coded by the binary function $\min$ is dependent but not stable.
- As a corollary, on a subgraph-closed graph class every concept class definable in first-order logic has bounded sample complexity in the PAC model exactly when the class is nowhere dense.
- Theorem 7 of the source, that superflat classes of coloured digraphs are stable, shows that nowhere dense graph classes remain stable after colouring their vertices, so they are [monadically stable](monadically-stable-and-monadically-dependent-classes.md). For classes excluding some biclique as a subgraph (weakly sparse classes), nowhere density is moreover equivalent to monadic stability and to monadic dependence; the cited secondary sources derive the converse direction from this paper together with Dvořák's characterization of nowhere dense classes through induced subdivisions.

## Depends on

- [Stable, dependent, monadically stable and monadically dependent classes](monadically-stable-and-monadically-dependent-classes.md)

## Proof depends on

- [Stable, dependent, monadically stable and monadically dependent classes](monadically-stable-and-monadically-dependent-classes.md)

## Expansion

Needs a definition page for nowhere dense graph classes (shallow minors and subdivisions) and for monotone classes of structures. The proof uses the Podewski–Ziegler theorem that superflat graphs are stable (Fact 4), Lemma 5 to Lemma 7 (reduction from coloured digraphs to graphs) and Lemma 8; each is a separate page. The PAC corollary is a separate result. For the version assuming only a forbidden biclique, see [nowhere density and monadic tameness in weakly sparse graph classes](weakly-sparse-classes-nowhere-dense-iff-monadically-dependent.md).

## Sources

- H. Adler and I. Adler, "Interpreting nowhere dense graph classes as a classical notion of model theory", *European Journal of Combinatorics* 36, 2014, 322–330, [doi:10.1016/j.ejc.2013.06.048](https://doi.org/10.1016/j.ejc.2013.06.048); read in the accepted version ([open copy](https://eprints.whiterose.ac.uk/101104/)), whose numbering is cited here: Section 2 (Fact 1, nowhere dense classes, superflatness and Remark 2), Section 3 (stability and interpretations), Section 4, Theorem 7 (a superflat class of coloured digraphs of a fixed signature is stable, so colouring the vertices of a nowhere dense graph class keeps it stable), Section 5, Lemma 8, the definition of monotone classes, Theorem 9 and Corollary 10, with the boundary examples after Theorem 9.
- J. Gajarský, N. Mählmann, R. McCarty, P. Ohlmann, M. Pilipczuk, W. Przybyszewski, S. Siebertz, M. Sokołowski and S. Toruńczyk, "Flipper games for monadically stable graph classes", ICALP 2023, LIPIcs 261, 128:1–128:16, [doi:10.4230/LIPIcs.ICALP.2023.128](https://doi.org/10.4230/LIPIcs.ICALP.2023.128), open access ([PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol261-icalp2023/LIPIcs.ICALP.2023.128/LIPIcs.ICALP.2023.128.pdf)): Section 1, p. 128:3 (for classes excluding a fixed biclique as a subgraph, monadic stability and monadic dependence are both equivalent to nowhere denseness, following from Adler and Adler and from Dvořák).
- S. Toruńczyk, "Flip-width: Cops and Robber on dense graphs", FOCS 2023, 663–700, [doi:10.1109/FOCS57990.2023.00045](https://doi.org/10.1109/FOCS57990.2023.00045); read in the full version [arXiv:2302.00352v3](https://arxiv.org/abs/2302.00352v3) (22 March 2024, [PDF](https://arxiv.org/pdf/2302.00352v3) and TeX source), whose numbering is cited here: Section 3.2, Definition 3.6 (nowhere dense classes via shallow subdivisions) and Section 10.1, Fact 10.4 (for weakly sparse classes, nowhere dense if and only if monadically dependent).
- Z. Dvořák, "Induced subdivisions and bounded expansion", *European Journal of Combinatorics* 69, 2018, 143–148, [doi:10.1016/j.ejc.2017.10.004](https://doi.org/10.1016/j.ejc.2017.10.004); read in [arXiv:1706.05766v1](https://arxiv.org/abs/1706.05766v1) ([PDF](https://arxiv.org/pdf/1706.05766v1)), whose numbering is cited here: Theorem 5 (p. 3; nowhere dense classes characterized through graphs whose bounded-depth subdivisions occur as induced subgraphs).
