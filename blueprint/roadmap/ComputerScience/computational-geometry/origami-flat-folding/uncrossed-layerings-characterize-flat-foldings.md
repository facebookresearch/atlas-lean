# Uncrossed layerings characterize flat foldings

This page asks when a local flat folding of a finite crease pattern can be realized by an actual non-self-intersecting folded sheet. It reduces that question to conditions on the layer orders that are checked crease by crease.

Let $P$ be a finite crease pattern (finitely many creases) and $\varphi$ a local flat folding of $P$. The images of the creases partition the plane into *cells*, and a *layering* chooses, for each cell, a vertical order of its preimages. A *flat folding* is a local flat folding with a layering such that, for every $\varepsilon > 0$, the layering is consistent with a topological embedding of $P$ in three-dimensional space that is $\varepsilon$-close to the local flat folding. The local flat folding $\varphi$ *comes from* a flat folding when some layering of it makes it a flat folding. A cross-section through a crease meets layers of the two adjacent cells. Two layers of the same cell may be joined by the crease (a *creased pair*), and a layer of each cell may be joined into one *uncreased layer* spanning both cells. Two uncreased layers *cross* at the crease when their vertical order in one cell is the reverse of their order in the other. Two creased pairs on the same crease line *alternate* when their layers interleave in the vertical order. In a labeled crease pattern each crease is marked as a mountain or valley fold, and the order of a creased pair must agree with that label.

**Lemma.** For finite crease patterns, a local flat folding comes from a flat folding exactly when it has a layering that is *uncrossed*: at each crease, uncreased layers do not cross, no uncreased layer passes between two layers joined by a crease (taco-tortilla), creased pairs on the same crease line do not alternate (taco-taco), and fold labels are respected.

## Depends on

- [Definition of flat foldings of crease patterns](definition-of-flat-foldings-of-crease-patterns.md)

## Proof depends on

None.

## Sources

- David Eppstein, "Computational Complexities of Folding", Journal of Information Processing 33, pp. 954–973, 2025, <https://doi.org/10.2197/ipsjjip.33.954>; read in arXiv:2410.07666v1, <https://arxiv.org/abs/2410.07666v1>: Section 2, the lemma (lem:uncrossed) that a flat folding exists exactly when an uncrossed layering does, in the numbering of that version.
