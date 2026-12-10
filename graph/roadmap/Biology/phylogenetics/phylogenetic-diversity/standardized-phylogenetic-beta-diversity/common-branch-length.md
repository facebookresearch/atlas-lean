# Common branch length

Let $T$ be a finite rooted tree with positive edge weights $w_e$ and tip (leaf) set $S$. For an edge $e$, the tips below $e$ are the tips of the subtree rooted at the child endpoint of $e$. For every nonempty tip sample $R \subseteq S$, including a sample of one tip, let $T(R)$ be the set of edges $e$ such that at least one tip of $R$ lies below $e$ and at least one tip of $R$ does not. For nonempty samples $A, B \subseteq S$ the **common branch length** is

$$\mathrm{CBL}(T,A,B) = \sum_{e \in T(A)\cap T(B)} w_e,$$

the total weight of the edges that $T(A)$ and $T(B)$ share. It describes similarity rather than difference and is closely related to PhyloSor and to [UniFrac](../../distance-methods/tree-distances-consensus-and-supertrees/unifrac-distances/README.md).

## Relation to standardized scores

Its standardization against sample richness is its [standardized value](../../../../Probability/not-yet-classified/part-17/standardized-selection/standardized-value.md) under the null model in which $A$ and $B$ are independent and uniformly distributed on the subsets of $S$ of sizes $a = |A|$ and $b = |B|$, when the null variance is positive: the common length index $\mathrm{CLI}(T,A,B)$.

## Expansion

Statement prerequisites:

None; the deterministic quantity uses only the specified finite weighted tree and tip sets.

Proof prerequisites:

None. The common length is defined directly from the two edge sets.

## Sources

- C. Tsirogiannis and B. Sandel, *Fast computations for measures of phylogenetic beta diversity*, PLoS ONE 11(4) (2016), e0151167: "The Common Branch Length" (p. 7), where $T(R)$ is introduced as the smallest subtree of $T$ containing $R$, and Eq. (8); the edges of $T(R)$ as described in the proof of Theorem 4 (p. 8: an edge is not in $T(A)$ when all or none of $A$ lies below it) and in "Computing the value of CBL for a given pair of samples" (p. 11: an edge of $T(R)$ has $0 < s_R(e) < |R|$); the relation to PhyloSor and UniFrac in the introduction (p. 2). <https://doi.org/10.1371/journal.pone.0151167> (PMCID: PMC4824508)
