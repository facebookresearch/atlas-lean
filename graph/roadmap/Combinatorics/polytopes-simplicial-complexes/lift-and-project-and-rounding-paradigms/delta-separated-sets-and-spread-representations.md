# Spread representations and Δ-separated sets

The notions the structure theorem is stated in: a representation by unit vectors whose squared distances form a semimetric of negative type, a lower bound on their average, and a pair of sets every cross pair of which is far apart.

**Definition ($\ell_2^2$ representation, unit).** An $\ell_2^2$ *representation* of a graph assigns a vector $v_i \in \mathbb{R}^d$ to each node so that $\lVert v_i - v_j \rVert^2 + \lVert v_j - v_k \rVert^2 \ge \lVert v_i - v_k \rVert^2$ for all $i, j, k$, making the squared distances a [semimetric of negative type](negative-type-metric-and-goemans-linial-sdp.md); different nodes may get equal vectors. It is a *unit $\ell_2^2$ representation* when every point lies on the unit sphere.

**Definition ($c$-spread).** An $\ell_2^2$ representation is *$c$-spread* when

$$\sum_{i < j} \lVert v_i - v_j \rVert^2 \ge 4c(1 - c)\,n^2.$$

**Definition ($\Delta$-separated).** For $v_1, \dots, v_n \in \mathbb{R}^d$ and $\Delta \ge 0$, two disjoint sets $S, T \subseteq \{1, \dots, n\}$ of indices are *$\Delta$-separated* when $\lVert v_i - v_j \rVert^2 \ge \Delta$ for every $i \in S$ and $j \in T$.

## Depends on

- [Negative-type metrics and the Goemans–Linial SDP relaxation](negative-type-metric-and-goemans-linial-sdp.md)

## Proof depends on

None.

## Sources

- S. Arora, S. Rao and U. Vazirani, "Expander flows, geometric embeddings and graph partitioning", *Journal of the ACM* 56(2) (2009), Article 5, pp. 5:1–5:37, doi:[10.1145/1502793.1502794](https://doi.org/10.1145/1502793.1502794); the published article, open on an author's page at [berkeley.edu](https://people.eecs.berkeley.edu/~vazirani/pubs/arvjacm.pdf): Section 2, Definition 1 and equation (7), p. 5:8, and Definitions 2 and 3, pp. 5:8–5:9.
