# Law of the Kingman coalescent tree

This page identifies the law of the ranked, labelled genealogical tree traced by Kingman's coalescent, in which pairs of labelled lineages merge at a common rate. It then compares the tree's unlabelled version with the Yule tree.

**Setting.** Let $\mathbb T_n$ be the set of rooted binary tree shapes with $n$ labelled tips. A *ranked* labelled tree is a tree in $\mathbb T_n$ together with a total order on its internal vertices in which every vertex comes before its descendants. The *Kingman $n$-coalescent* starts from $n$ particles labelled $1,\dots,n$. Each pair of particles merges into one new particle independently and at the same rate $c>0$, until one particle is left. Its genealogy is a labelled tree in $\mathbb T_n$, ranked by the reverse of the chronological order of the mergers, so the last merger, at the root, comes first. The *Yule tree* with $n$ tips is the ranked tree shape traced by a pure-birth process in which every particle splits into two independently at rate $b>0$. That process starts from one particle, stops when there are $n$ particles, and is ranked by the chronological order of the splits.

**Proposition.** For every $n\ge2$, the Kingman coalescent tree is uniform on ranked labelled trees, so its unlabelled shape has the same law as a Yule tree. Forgetting the labels of a Kingman tree with $n$ tips gives a ranked tree shape with the law of the Yule tree with $n$ tips.

## Sources

- Amaury Lambert, "Probabilistic Models for the (sub)Tree(s) of Life", arXiv:1603.03705: Propositions 3.4–3.6 (Kingman tree shape law). <https://doi.org/10.48550/arXiv.1603.03705> Published version: Brazilian Journal of Probability and Statistics 2017, 31(3) 415-475, <https://doi.org/10.1214/16-BJPS320>.
