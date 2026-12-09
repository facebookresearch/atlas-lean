# Statistical consistency of GTM pipelines

This page concerns divide-and-conquer pipelines for phylogeny estimation. Such a pipeline decomposes a starting tree into subsets, estimates a tree on each subset and merges these trees with the Guide Tree Merger. The question is when the pipeline converges to the true tree as the amount of data grows.

**Setting.** A tree estimation method is statistically consistent under a model of evolution $\Phi$ if, on data generated under $\Phi$, it provably converges to the true tree as the amount of data increases.

The pipeline runs in four steps:

1. A method $X$ computes a starting tree $T_0$ on the species set.
2. The species set is divided into disjoint subsets by deleting edges of $T_0$ and taking the leaf sets of the resulting components.
3. A method $Y$ computes a subset tree (constraint tree) on each subset.
4. GTM (the Guide Tree Merger) merges the subset trees, using $T_0$ as its guide tree, so the starting tree and the guide tree coincide.

Given leaf-disjoint constraint trees and a guide tree, GTM connects the constraint trees with new edges. It does so to form a tree that induces every constraint tree and misses as few guide-tree bipartitions as possible among such trees.

The theorem's example uses the following methods and model:

- NJst and ASTRAL are species tree estimation methods that combine gene trees.
- Under the multispecies coalescent with GTR sequence evolution (the MSC+GTR model), gene trees evolve within the species tree under the multispecies coalescent. Sequences then evolve down each gene tree under the Generalized Time Reversible model.

**Theorem.** If, under a model of evolution $\Phi$, the method computing the starting/guide tree and the method computing the subset trees are both statistically consistent, then the pipeline that decomposes by deleting edges of the starting tree, estimates subset trees and merges them with GTM is statistically consistent under $\Phi$. For example, an NJst starting tree with ASTRAL subset trees gives a pipeline consistent under the multispecies coalescent with GTR sequence evolution.

## Expansion

With enough data the starting tree equals the true tree, its edge-deletion subsets are convex, the subset trees equal the induced true subtrees, no guide-tree edge is collapsed, and GTM returns the true tree.

## Sources

- Smirnov V, Warnow T, "Unblended disjoint tree merging using GTM improves species tree estimation" (2020), Theorem 3 (statistical consistency), <https://doi.org/10.1186/s12864-020-6605-1>, PMCID PMC7161100.
