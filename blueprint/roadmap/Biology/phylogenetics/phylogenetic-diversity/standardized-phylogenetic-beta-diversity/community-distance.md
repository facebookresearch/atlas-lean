# Community distance

Let $T$ be a finite rooted tree with positive edge weights $w_e$ and tip (leaf) set $S$. For tips $u, v$ let $\mathrm{cost}(u,v)$ be the total weight of the path between them, so $\mathrm{cost}(u,u) = 0$. For nonempty tip samples $A, B \subseteq S$ with $|A| = a$ and $|B| = b$, the **community distance** is

$$\mathrm{CD}(T,A,B) = \frac{1}{ab}\sum_{u\in A}\sum_{v \in B}\mathrm{cost}(u,v),$$

the mean cost of the $ab$ paths from a tip of $A$ to a tip of $B$. It is the two-sample analogue of the [mean pairwise distance](../moments-of-the-phylogenetic-mean-pairwise-distance/README.md). The two samples may differ in size and may overlap. $\mathrm{CD}(T,A,A)$ is generally not zero, so the community distance is not a dissimilarity.

## Relation to standardized scores

Its standardization against sample richness is its [standardized value](../../../../Probability/not-yet-classified/part-17/standardized-selection/standardized-value.md) under the null model in which $A$ and $B$ are independent and uniformly distributed on the subsets of $S$ of sizes $a$ and $b$, when the null variance is positive: the β net relatedness index $\mathrm{NRI}_\beta(T,A,B)$.

## Depends on

None; the deterministic quantity uses only the specified finite weighted tree and tip sets.

## Proof depends on

None. The two-sample average is defined directly from the weighted paths.

## Sources

- C. Tsirogiannis and B. Sandel, *Fast computations for measures of phylogenetic beta diversity*, PLoS ONE 11(4) (2016), e0151167: "The Community Distance" (p. 4) and Eq. (1); the remark on $\mathrm{CD}(T,A,A)$ is in the introduction (p. 2). <https://doi.org/10.1371/journal.pone.0151167> (PMCID: PMC4824508)
