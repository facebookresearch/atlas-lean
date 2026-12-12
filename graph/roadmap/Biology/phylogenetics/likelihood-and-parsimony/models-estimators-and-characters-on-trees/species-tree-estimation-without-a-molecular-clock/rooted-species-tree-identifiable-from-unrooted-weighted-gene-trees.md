# Rooted species tree identifiable from unrooted weighted gene trees

Without a molecular clock, the rooted topology of a species tree is determined by the law of the leaf-to-leaf distances of a single gene tree drawn from the multispecies coalescent with rate-weighted branch lengths, even though no gene root is observed.

**Setting.** A [species tree](../../../../coalescent-theory/multispecies-coalescent/species-tree.md) $T$ on the taxa $\{1, \dots, n\}$ is a rooted binary tree whose internal branches carry lengths in coalescent units. It is [admissible](../../../../coalescent-theory/multispecies-coalescent/admissible.md) when each taxon labels exactly one leaf and every internal branch below the root has positive length. It is completed by positive pendant lengths $\tau_i$, one for the branch incident to each leaf $i$, and by mutation rates $\mu_C > 0$ indexed by the [clusters](../../../../coalescent-theory/multispecies-coalescent/clusters.md) $C$ of $T$, that is, by the branches, including the ancestral population above the root. The rates may vary independently among branches, so there is no molecular-clock hypothesis.

One gene is sampled per species. Its gene tree is drawn from the [weighted multispecies coalescent](weighted-gene-prob.md):
- Within each branch of $T$, Kingman's coalescent runs for the branch's length, with exponential holding times of rate $\binom{k}{2}$ for $k$ lineages and a uniformly chosen merging pair.
- Daughter populations evolve independently.
- The ancestral population runs until one lineage remains.
- Each segment of a lineage in branch $C$ contributes its duration times $\mu_C$ to the distance between leaves $a$ and $b$ whenever the lineage carries exactly one of them.

The observable is the joint law of the [array](gene-distances.md) $(\delta_{ab})_{a,b}$ of all leaf-to-leaf distances.

**Theorem.** Let $n \ge 3$, and let $(T_1, \tau^{(1)}, \mu^{(1)})$ and $(T_2, \tau^{(2)}, \mu^{(2)})$ be admissible species trees with positive pendant lengths and positive rates on their clusters. If their weighted multispecies coalescents give the same joint law of all leaf-to-leaf distances, then $T_1$ and $T_2$ have the same clusters, that is, the same rooted topology.

## Remarks

The source's claims beyond the statement above.

- Proposition 1: "Let (x, y, z) be an arbitrary permutation of (1, 2, 3). The event $\mathcal{E}_I = \{\delta_{xy} \le \delta_{xy}^{(1/2)}, \delta_{xz} > \delta_{xz}^{(1/2)}, \delta_{yz} > \delta_{yz}^{(1/2)}\}$ has positive probability and implies that the rooted topology of G is xy|z." Here, for $\beta \in [0, 1]$, "$\delta_{xy}^{(\beta)}$ is the smallest number α ∈ [0, 1] such that $P[\delta_{xy} \le \alpha] \ge \beta$." (Section 3.1).
- Proposition 2: "Using the notation of Proposition 1, we have $E[\delta_{xz} - \delta_{yz} \mid \mathcal{E}_I] = \Delta_{xy}$, almost surely." With "the species-based difference $\Delta_{xy} = \mu_{rx} - \mu_{ry}$", the source continues: "From the values of $\Delta_{xy}$, x, y ∈ X, we can solve for $\mu_{rx}$, x ∈ X. Hence, combining the properties of the Farris transform with Propositions 1 and 2, we arrive at Theorem 3." (Section 3.1).

## Sources

- G. Dasarathy, E. Mossel, R. Nowak, S. Roch, "Coalescent-based species tree estimation: a stochastic Farris transform", arXiv:1707.04300 (2017): Theorem 3 (identifiability of the rooted species tree from unrooted weighted gene trees), Propositions 1–2 (fixing the rooted gene-tree topology and the height-difference formula). <https://doi.org/10.48550/arXiv.1707.04300> Published version: Journal of Mathematical Biology (2022), <https://doi.org/10.1007/s00285-022-01731-5>.
