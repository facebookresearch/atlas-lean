# MSC anchored matrices give the species tree

Under the multispecies coalescent, the negative log probabilities of gene-tree quartet topologies can be summed over anchors into distance matrices between species. This page asks whether these matrices, built from the true probabilities, are additive and which tree they describe.

Let $T$ be a species tree on leaf set $\mathcal{L}$ with positive internal branch lengths in coalescent units. A distance matrix is *additive* when it is the matrix of path lengths between the leaves of a tree with edge lengths, and that tree is unique. For $\mathcal{L}' \subseteq \mathcal{L}$, $T|_{\mathcal{L}'}$ denotes $T$ restricted to $\mathcal{L}'$, and an additive matrix on $\mathcal{L}'$ represents the true species tree topology when its tree is topologically identical to $T|_{\mathcal{L}'}$. Write $ab.uv$ for the quartet topology $ab|uv$, and let $p(ab.uv)$ be the probability that a gene tree drawn from the multispecies coalescent on species tree $T$ induces $ab|uv$.

For anchor leaves $u, v$ and leaves $a, b \in \mathcal{L}\setminus\{u,v\}$, define $D^*_{uv}[a,b] = -\ln p(ab.uv)$ on $\mathcal{L}\setminus\{u,v\}$. In the sums below, $u$ ranges over $\mathcal{L}\setminus\{a,b,v\}$ and $v$ over $\mathcal{L}\setminus\{a,b\}$.

**Theorem.** Given the true quartet probabilities $p(ab.uv)$, the matrices $D^*_{uv}$, $D^*_v[a,b] = \sum_u -\ln p(ab.uv)$ and $D^*[a,b] = \sum_{v}\sum_{u} -\ln p(ab.uv)$ are additive and represent the true species tree topology on $\mathcal{L}\setminus\{u,v\}$, $\mathcal{L}\setminus\{v\}$ and $\mathcal{L}$.

## Depends on

- [The multispecies coalescent](../../../coalescent-theory/multispecies-coalescent/gene-tree-prob.md)

## Proof depends on

- [Anchored distance matrices are additive](anchored-distance-matrices-are-additive.md)
- [MSC anchored distance is minus log probability](msc-anchored-distance-is-minus-log-probability.md)

## Sources

- E. Sayyari, S. Mirarab, "Anchoring quartet-based phylogenetic distances and applications to species tree reconstruction", BMC Genomics 17 (Suppl. 10) (2016) 783, Theorem 3, <https://doi.org/10.1186/s12864-016-3098-z>, PMCID PMC5123309.
