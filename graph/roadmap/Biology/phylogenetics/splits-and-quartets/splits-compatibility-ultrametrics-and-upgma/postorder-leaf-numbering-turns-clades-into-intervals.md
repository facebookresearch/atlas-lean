# Postorder numbering turns clades into intervals

Let $T$ be a rooted tree on $[n]$ in which every internal vertex has at least two children, and fix an order of the children of each internal vertex. The postorder traversal of $T$ visits a vertex after it has visited, in the fixed order, the subtrees of all its children. Number the leaves $1,2,\ldots,n$ in the order in which this traversal visits them, and for a vertex $v$ let $\ell(v)$ and $\rho(v)$ be the smallest and the largest number of a leaf that is a descendant of $v$.

Then for every vertex $v$ the numbers of the leaves that are descendants of $v$ are exactly $\ell(v),\ell(v)+1,\ldots,\rho(v)$. If $v$ is internal with children $c_1,\ldots,c_k$, then

$$
\ell(v)=\min_{1\le i\le k}\ell(c_i),\qquad \rho(v)=\max_{1\le i\le k}\rho(c_i).
$$

## Depends on

- [Rooted trees on labelled leaves, their clades and the Robinson–Foulds distance](rooted-trees-on-labelled-leaves-and-their-clades.md)

## Proof depends on

Dependencies not recorded.

## Expansion

A good expansion adds and links the pages that a proof of the lemma needs. The read source states the property without proof (Algorithm, p. 1397) and credits the numbering to W. H. E. Day's 1985 paper, which was not read here.

## Sources

- S. Briand, C. Dessimoz, N. El-Mabrouk and Y. Nevers, [A linear time solution to the labeled Robinson–Foulds distance problem](https://doi.org/10.1093/sysbio/syac028), Syst. Biol. 71 (2022), 1391–1403, Algorithm, p. 1397, for the renumbering of the leaves of the first tree in postorder, under which each clade is a contiguous run of numbers summarized by its smallest and largest values, and Appendix, Algorithm 2 (buildX), lines 4–18, p. 1402, for the minimum and maximum computed from the children.
- W. H. E. Day, [Optimal algorithms for comparing trees with labeled leaves](https://doi.org/10.1007/BF01908061), J. Classification 2 (1985), 7–28 (not read; unverified); the renumbering is his, as described by Briand, Dessimoz, El-Mabrouk and Nevers.
