# Level-1 explainable graphs are weakly chordal and perfect

Use the class Lev-1-Ex from [the near-cograph characterization](near-cograph-characterization-of-level-1-explainable-graphs.md).

**Lemma 4.28 and Theorem 4.29.** Lev-1-Ex graphs contain no induced cycle $C_k$ and no induced complement $\overline{C_k}$ for $k \ge 5$; hence they are weakly chordal and therefore perfect.

## Depends on

- [Near-cograph characterization of level-1 explainable graphs](near-cograph-characterization-of-level-1-explainable-graphs.md)
- [Perfect graph](../../../../GraphTheory/graph-coloring/chi-boundedness-and-hereditary-graph-classes/perfect-graphs/is-perfect.md)

## Proof depends on

- [Heredity of level-1 explainable graphs](structure-of-level-1-explainable-graphs.md)
- The strong perfect graph theorem, cited below, which has no page of its own: a graph with no induced odd cycle of length at least $5$ and no induced complement of such a cycle is perfect

## Proof sketch

Long holes and antiholes are primitive and far from being cographs after one vertex deletion, so they are not near-cographs; with heredity they cannot occur.

## Sources

- A. Lindeberg, G. E. Scholz, N. Wieseke, M. Hellmuth, "Orthology and Near-Cographs in the Context of Phylogenetic Networks", *Algorithms for Molecular Biology* 20(1) (2025), 19, Lemma 4.28 and Theorem 4.29, <https://doi.org/10.1186/s13015-025-00285-7> (preprint arXiv:2502.08746).
- M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, "The strong perfect graph theorem", *Annals of Mathematics* 164 (2006), 51–229, <https://doi.org/10.4007/annals.2006.164.51> (not read; unverified), for the last implication.
