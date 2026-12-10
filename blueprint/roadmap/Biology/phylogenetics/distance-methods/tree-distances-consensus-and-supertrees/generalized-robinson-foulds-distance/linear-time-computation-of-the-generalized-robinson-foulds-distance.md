# Linear-time computation of the generalized Robinson-Foulds distance

**Lemma 3.** For rooted phylogenetic trees $T_1, T_2$ with $n = |L(T_1) \cup L(T_2)|$, the generalized Robinson-Foulds distance $GRF(T_1, T_2)$ can be computed in $O(n)$ time.

The key identity removes the quadratic double sums over clusters. Let $\delta_T(x)$ be the depth of leaf $x$, so that $x$ lies in exactly $\delta_T(x) + 1$ clusters of $T$, and let $\hat S(T) = \sum_{C \in \mathcal C(T)} |C| = \sum_{x \in L(T)} (\delta_T(x) + 1)$, a Sackin-type index. For any set of labels $X$, using $|C \oplus X| = |C| + |X| - 2|C \cap X|$,

$$\sum_{C \in \mathcal C(T)} |C \oplus X| = \hat S(T) + |\mathcal C(T)|\,|X| - 2 \sum_{x \in X \cap L(T)} (\delta_T(x) + 1),$$

and therefore

$$\sum_{x \in \mathcal C(T_1)} \sum_{y \in \mathcal C(T_2)} |x \oplus y| = |\mathcal C(T_2)|\,\hat S(T_1) + |\mathcal C(T_1)|\,\hat S(T_2) - 2 \sum_{i \in L(T_1) \cap L(T_2)} (\delta_{T_1}(i) + 1)(\delta_{T_2}(i) + 1).$$

The double sums in $GRF$ are this total minus the corresponding sums restricted to the common clusters $\mathcal C(T_1) \cap \mathcal C(T_2)$. These clusters form a hierarchy (any two are nested or disjoint), that is, the cluster set of a forest $H$ whose leaves are the common taxa $L(T_1) \cap L(T_2)$ (each common taxon $x$ gives the common singleton $\{x\}$); $H$ need not be a single tree. A common taxon $x$ lies in exactly $\delta_H(x) + 1$ common clusters, where $\delta_H(x)$ is the depth of $x$ in its component of $H$, and a taxon outside $L(T_1) \cap L(T_2)$ lies in none. Hence the same identity gives, for example,

$$\sum_{y \in \mathcal C(T_1) \cap \mathcal C(T_2)} \; \sum_{x \in \mathcal C(T_1)} |x \oplus y| = |\mathcal C(T_1)| \sum_{i \in L(T_1) \cap L(T_2)} (\delta_H(i) + 1) + \big|\mathcal C(T_1) \cap \mathcal C(T_2)\big|\,\hat S(T_1) - 2 \sum_{i \in L(T_1) \cap L(T_2)} (\delta_H(i) + 1)(\delta_{T_1}(i) + 1),$$

and symmetrically with $T_2$.

*Source note.* The source's proof of Lemma 3 prints: "Now, $H = \mathcal C(T_1) \cap \mathcal C(T_2)$ are the sets of clusters of a phylogenetic tree on $\{1, \dots, m\}$ with $O(m)$ nodes and, therefore, $(\delta_H(1), \dots, \delta_H(m))$ can be computed in $O(m)$ time", where $L(T_1) = \{1, \dots, m\}$, and it then sums $(\delta_H(i)+1)(\delta_{T_1}(i)+1)$ over $i = 1, \dots, m$. With overlapping taxa this is not so: for $T_1 = ((1,2),(3,4))$ and $T_2 = ((1,2),(3,4),5)$ the common clusters are $\{1\}, \{2\}, \{3\}, \{4\}, \{1,2\}, \{3,4\}$, and no cluster contains all of $\{1,2,3,4\}$, so they are the clusters of a forest of two trees, not of a phylogenetic tree on $\{1,\dots,4\}$; and a taxon of $T_1$ missing from $T_2$ lies in no common cluster at all. The page therefore uses depths in the forest $H$ and sums over the common taxa only. Lemma 3 is unaffected, since forest depths are also computable in linear time.

## Depends on

- [Generalized Robinson-Foulds distance is a metric](generalized-robinson-foulds-distance-is-a-metric.md)
- [RF distance is at most GRF distance](rf-distance-is-at-most-grf-distance.md)
- [GRF is not uniformly bounded by a multiple of RF](grf-is-not-uniformly-bounded-by-a-multiple-of-rf.md)

## Expansion

Postorder traversals give the depths and $\hat S(T_1), \hat S(T_2)$ in linear time, and Day's algorithm computes the cluster sets and their intersection $\mathcal C(T_1) \cap \mathcal C(T_2)$ in $O(n)$ time even with overlapping taxa. All remaining quantities are sums over leaves of products of depths, so the whole formula is evaluated in $O(n)$, matching the linear time of the classical Robinson-Foulds distance; direct evaluation of the definition would take $O(n^3)$ with sorted cluster lists or $O(n^2 \log n)$ with bit vectors.

## Sources

- M. Llabrés, F. Rosselló, G. Valiente, "The generalized Robinson-Foulds distance for phylogenetic trees", Journal of Computational Biology 28(12):1181-1195 (2021), Lemma 2, Corollary 1 and Lemma 3 with its proof (Section 3.3), <https://doi.org/10.1089/cmb.2021.0342>, PMCID PMC8742253.