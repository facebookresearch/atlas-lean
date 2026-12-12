# Spread representations and Δ-separated sets

The two notions the structure theorem is stated in: a set of unit vectors whose average pairwise squared distance is bounded below, and a pair of sets every cross pair of which is far apart.

**Definition ($\Delta$-separated).** For vectors $v_1, \dots, v_n \in \mathbb{R}^d$ and $\Delta \ge 0$, two disjoint sets $S, T$ of vectors are *$\Delta$-separated* when $\lVert v_i - v_j \rVert^2 \ge \Delta$ for every $v_i \in S$ and $v_j \in T$.

**Definition (unit $\ell_2^2$ representation, $c$-spread).** A *unit $\ell_2^2$ representation* is a set of vectors of norm at most one whose squared Euclidean distances satisfy the triangle inequality $\lVert v_i - v_j \rVert^2 + \lVert v_j - v_k \rVert^2 \ge \lVert v_i - v_k \rVert^2$. It is *$c$-spread* when $\sum_{i,j} \lVert v_i - v_j \rVert^2 \ge c n^2$, so that a constant fraction of the pairs are at constant distance.

## Depends on

- [Negative-type metrics and the Goemans–Linial SDP relaxation](negative-type-metric-and-goemans-linial-sdp.md)

## Proof depends on

None.

## Sources

- S. Arora, S. Rao and U. Vazirani, "Expander flows, geometric embeddings and graph partitioning", *Journal of the ACM* 56(2) (2009), Article 5, doi:[10.1145/1502793.1502794](https://doi.org/10.1145/1502793.1502794); read in the authors' full version dated 12 April 2004, hosted at [berkeley.edu](https://people.eecs.berkeley.edu/~vazirani/pubs/arvfull.pdf), whose numbering is used and whose text was not checked against the published article: Section 2, Definition 3 and the definitions of a unit $\ell_2^2$ representation and of spreading preceding it.
