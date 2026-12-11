# Colless index of two trees joined at the root

Join two finite rooted bifurcating trees $L,R$ on disjoint, nonempty taxon sets at a new root. Each taxon labels exactly one leaf. If $n_L$ and $n_R$ are the numbers of leaves, the unnormalized [Colless index](colless-index.md) of the joined tree satisfies

$$
C(L\star R)=C(L)+C(R)+|n_L-n_R|.
$$

No order on the two children is needed. The last term is contributed by the new root; no old vertex gains or loses any descendant leaves. When the two subtrees have the same number of leaves, the new root contributes zero even if the subtrees have different shapes.

## Sources

- T. M. Coronado et al., [“On the minimum value of the Colless index and the bifurcating trees that achieve it”](https://doi.org/10.1007/s00285-020-01488-9), *Journal of Mathematical Biology* 80 (2020), 1993–2054. [Author manuscript, §2, Definition 3 and Lemma 1](https://arxiv.org/abs/1907.05064v2): the lemma puts the larger subtree first, equivalently giving the absolute difference for unordered children.
