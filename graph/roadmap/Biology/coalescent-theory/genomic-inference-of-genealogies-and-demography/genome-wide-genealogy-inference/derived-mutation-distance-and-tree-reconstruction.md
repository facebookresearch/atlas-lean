# Derived-mutation distance and tree reconstruction

Let $\mathcal T$ be a [mutated genealogy](../mutated-genealogy.md) of $n$ haplotypes at $L$ sites: a rooted binary tree on the haplotypes $1, \dots, n$, recorded by its clusters (the sets of haplotypes below its vertices), with the mutation of each site on one branch of $\mathcal T$, the branch above a vertex other than the root, as under the infinite-sites model without recombination. A haplotype carries the derived [allele](../allele.md) at a site when it lies below the branch that carries the mutation of that site, and the ancestral allele otherwise. The [derived-mutation distance](../derived-distance.md) $d(x, y)$ from a haplotype $x$ to a haplotype $y$ on a finite set of sites is the number of sites at which $x$ carries the derived allele and $y$ the ancestral one; write $d(i, j)$ for the [distance](../distance.md) from the haplotype $i$ of $\mathcal T$ to its haplotype $j$, which need not equal $d(j, i)$. Let $M_{ij}$ be the cluster of the [most recent common ancestor](../mrca.md) of $i$ and $j$: the haplotypes that lie in every cluster of $\mathcal T$ containing both $i$ and $j$.

**Distance and coalescence order.** For all haplotypes $i$ and $j$, $d(i, j)$ is the [number of mutations on the path](../path-mutations.md) from $i$ up to the most recent common ancestor of $i$ and $j$: the number of sites whose mutation lies on the branch above a vertex whose cluster $C$ satisfies $i \in C \subsetneq M_{ij}$. The tree carries no times; say that $j$ coalesces with $i$ strictly before $j'$ does when $M_{ij} \subsetneq M_{ij'}$. In that case $d(i, j) \le d(i, j')$, and $d(i, j) < d(i, j')$ when some mutation lies on the lineage of $i$ between the two coalescence events, that is, on the branch above a vertex whose cluster $C$ satisfies $M_{ij} \subseteq C \subsetneq M_{ij'}$.

**Tree building.** Suppose that [every branch carries a mutation](../every-branch-mutated.md): each cluster of $\mathcal T$ other than $\{1, \dots, n\}$ lies below the branch that carries the mutation of some site. Run the [agglomerative tree builder](../builder-step.md) on the matrix $d$. Its states are pairs $(P, F)$ of sets of clades (sets of haplotypes), the current clades $P$ and the clades $F$ formed so far; it starts from $P = F = \{\{1\}, \dots, \{n\}\}$, and a step replaces two [mutual nearest](../is-mutual-nearest.md) current clades $A$ and $B$ by $A \cup B$, which also joins $F$. Two distinct current clades $A$ and $B$ are mutual nearest when $d(a, b) < d(a, c)$ and $d(b, a) < d(b, c)$ for all $a \in A$, $b \in B$ and every haplotype $c$ of a current clade other than $A$ and $B$; when $A$ and $B$ are the only current clades, they are mutual nearest. The [criterion of Speidel et al.](../is-mutual-nearest-avg.md) compares instead the average distances

$$\bar d(C, D) = \frac{1}{|C|\,|D|} \sum_{x \in C} \sum_{y \in D} d(x, y)$$

between clades, the matrix that replacing the rows and columns of two merged clades by their clade-size-weighted averages maintains: two distinct current clades $A$ and $B$ satisfy it when $\bar d(A, B) \le \bar d(A, C)$ for every current clade $C \ne A$ and $\bar d(B, A) \le \bar d(B, C)$ for every current clade $C \ne B$. In every state $(P, F)$ that the builder reaches from its start in finitely many steps, possibly none:

- two distinct current clades $A$ and $B$ are mutual nearest if and only if $A \cup B$ is a cluster of $\mathcal T$, that is, they are siblings in $\mathcal T$, and if and only if they satisfy the criterion of Speidel et al.;
- if at least two current clades remain, some two current clades are mutual nearest;
- every step from $(P, F)$ leads to a state with one current clade fewer;
- if no step is possible from $(P, F)$, then $P = \{\{1, \dots, n\}\}$ and $F$ is the set of clusters of $\mathcal T$.

So every run of the builder ends after $n - 1$ steps, having formed exactly the clusters of $\mathcal T$: it reconstructs the topology of $\mathcal T$.

**The Li–Stephens distance.** Let $x$ be a target haplotype and $h_1, \dots, h_K$ a panel of $K$ haplotypes, read at the sites $0, \dots, T$, let $0 < p < 1$ with $p \ne 1/2$, and let $\rho$ be a real switch probability. In the [Li–Stephens copying model](../../../population-structure/li-stephens-haplotype-copying-model/hmm.md) with $K$ reference haplotypes, initial weights $1/K$ and transition weights $(1 - \rho)[k = k'] + \rho/K$ from $h_k$ to $h_{k'}$, where $[k = k']$ is $1$ if $k = k'$ and $0$ otherwise, replace the emission weights by [those of Speidel et al.](../derived-hmm.md): copying $h_k$ at a site has weight $p$ when $x$ carries the derived allele there and $h_k$ the ancestral one, and $1 - p$ otherwise. Let $W_k(\ell)$ be the joint weight of $x$ and of copying $h_k$ at the site $\ell$: the sum, over the copying paths $z$ with $z_\ell = k$, of the products of their initial, transition and emission weights. The [position-specific distance](../ls-distance.md) from $x$ to $h_k$ at $\ell$ is

$$d_\rho(x, h_k; \ell) = \frac{\log\big(K\, W_k(\ell)\big) - (T + 1) \log(1 - p)}{\log\big(p/(1 - p)\big)},$$

with $\log$ the natural logarithm. Then $d_0(x, h_k; \ell) = d(x, h_k)$, the derived-mutation distance on the sites $0, \dots, T$, and $d_\rho(x, h_k; \ell) \to d(x, h_k)$ as $\rho \to 0^+$, the limit of no recombination.

## Remarks

**The source's claims beyond the statement above.** Speidel et al. run the tree builder with the criterion of equation (1) on the matrix of derived mutations (Supplementary Note, Section 2.3, pp. 4–6). The builder merges all carriers of a SNP before it joins them with non-carriers (Proposition 2.1), and if some gene tree is consistent with the data it ends with one cluster (Proposition 2.2). So the tree it builds is consistent with the gene tree and contains every branch that carries a mutation. If each recombination rate is zero or infinite, this applies to every region without recombination on its own (p. 6).

The transition probabilities of the copying model come from the recombination map times a constant factor (Section 3.3, p. 8).

## Expansion

A site is derived in $i$ and ancestral in $j$ exactly when its mutation lies on the lineage of $i$ below $\mathrm{MRCA}(i, j)$; mutations above the MRCA are shared by both, and those on the $j$ side are derived in $j$ only. As $j$ ranges over haplotypes joining $i$'s lineage at successively older nodes, the path from $i$ to the MRCA only lengthens. Sibling clades are mutual nearest because the branch above their parent carries a mutation (unless the parent is the root, when they are the last two clades).

## Sources

- L. Speidel, M. Forest, S. Shi and S. R. Myers, *A method for genome-wide genealogy estimation for thousands of samples*, Nat. Genet. 51 (2019), 1321–1329, <https://doi.org/10.1038/s41588-019-0484-x>, PMCID PMC7610517; Supplementary Information, Supplementary Note: Method details, Section 1 (p. 2): the number of derived mutations and its limit without recombination; Section 2.1 (p. 3): the tree builder, equations (1) and (2); Section 2.3 (pp. 4–6): Propositions 2.1 and 2.2, and the observation that the tree builder builds the correct tree when every branch carries a mutation; Sections 3.2–3.4 (pp. 6–9): the modified Li–Stephens model and the local number of derived mutations, equations (12)–(16) and (18)–(21).
