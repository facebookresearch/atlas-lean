# Intermediates preserve components and deficiency

This page compares the reaction graph and the deficiency of a reaction network (the core model) with those of a network obtained from it by inserting intermediate species (an extension model).

**Setting.** A *reaction network* has species, complexes (non-negative integer combinations of species) and reactions $y \to y'$ between complexes. An *intermediate* is a species $Y$ that is produced in at least one reaction, consumed in at least one reaction, and appears only in the complex consisting of $Y$ alone. A *core model* is a network on core complexes $y$. An *extension model* of it has complexes that are core complexes or intermediates $Y_1, \dots, Y_p$, has reactions only between these, and returns the core model when every path $y \to Y_{i_1} \to \dots \to Y_{i_k} \to y'$ through intermediates is collapsed into one reaction $y \to y'$ (directions preserved). Every intermediate is assumed to lie on such a path, that is, to be reachable from some core complex and to reach some core complex through reactions via intermediates only. The source's proofs use this, stating that it follows from the definition of intermediates. It does not, and without it the theorem below fails: adding a separate component $Y_1 \rightleftharpoons Y_2$ adds a connected component of the reaction graph with no core counterpart.

The *reaction graph* of a network has the complexes as nodes and an undirected edge between any two complexes that form a reaction. The *stoichiometric space* of a network is the span of the vectors $y' - y$ over its reactions. The *deficiency* of a network is the number of complexes minus the dimension of the stoichiometric space minus the number of connected components of the reaction graph. The conservation laws of the two models are compared in [Extension models preserve conservation laws](extension-models-preserve-conservation-laws.md).

**Theorem.** Let a core model and one of its extension models be given. Then core and extension models have the same number of connected components of the reaction graph and the same deficiency.

## Sources

- Elisenda Feliu and Carsten Wiuf, "Simplifying biochemical models with intermediate species", *Journal of The Royal Society Interface* 10 (2013), 20130484, <https://doi.org/10.1098/rsif.2013.0484>. Preprint version: arXiv:1303.6737 (2013), the argument on connected components of the reaction graph and the Remark on deficiency in the section "Proofs of theorems", <https://doi.org/10.48550/arXiv.1303.6737>.
