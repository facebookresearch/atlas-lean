# Kannan-Lawler-Warnow determining evolutionary trees using experiments

A rooted binary evolutionary tree on n taxa can be determined with order n log n experiments, each revealing which two of three taxa are most closely related, and this many experiments are necessary.

Let $T$ be an unknown rooted binary phylogenetic tree on a set $X$ of $n\ge3$ taxa. An experiment takes three taxa $a,b,c$ and returns the pair among them whose lowest common ancestor is deepest, i.e. the rooted triplet displayed by $T$.

**Theorem (Kannan–Lawler–Warnow, 1996).** Under the hypotheses above, $T$ can be determined with $O(n\log n)$ experiments by an algorithm running in time $O(n\log n)$ apart from the experiments, and every algorithm needs $\Omega(n\log n)$ experiments in the worst case:

$$
\#\text{experiments}=\Theta(n\log n).
$$

Taxa are inserted one at a time; each insertion locates the new taxon in the current tree by a balanced search guided by experiments. The lower bound follows because each experiment has three outcomes while there are $(2n-3)!!$ rooted binary trees.

## Depends on

- [A rooted binary tree is determined by its triplets](../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/eq-of-displays-triplet-iff.md)

## Proof depends on

- [A rooted binary tree is determined by its triplets](../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/eq-of-displays-triplet-iff.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Experiment (triplet query) model.
2. Insertion of taxa by centroid-based binary search in the partial tree.
3. O(n log n) upper bound and matching lower bound.

## Sources

- [S. Kannan, E. Lawler and T. Warnow, *Determining the Evolutionary Tree Using Experiments*, Journal of Algorithms (1996)](https://doi.org/10.1006/jagm.1996.0035)
