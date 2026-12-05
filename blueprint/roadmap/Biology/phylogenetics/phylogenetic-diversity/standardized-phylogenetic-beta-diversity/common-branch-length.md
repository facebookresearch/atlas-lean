# Common branch length

Let $T$ be a finite rooted tree with positive edge weights $w_e$ and tip (leaf) set $S$. For a nonempty tip sample $R \subseteq S$ let $T(R)$ be the smallest subtree of $T$ containing $R$. An edge lies in $T(R)$ exactly when $R$ has tips on both of its sides, so $T(R)$ need not contain the root, unlike the subtree used for [rooted diversity](../rooted-phylogenetic-diversity-under-rarefaction.md). For nonempty samples $A, B \subseteq S$ the **common branch length** is

$$\mathrm{CBL}(T,A,B) = \sum_{e \in T(A)\cap T(B)} w_e,$$

the total weight of the edges that $T(A)$ and $T(B)$ share. It describes similarity rather than difference and is closely related to PhyloSor and to [UniFrac](../../distance-methods/tree-distances-consensus-and-supertrees/unifrac-distances/README.md). A one-tip sample spans no edge, so $\mathrm{CBL}(T,A,B) = 0$ whenever $|A| = 1$ or $|B| = 1$.

## Relation to standardized scores

Its standardization against sample richness is its [standardized value](../../../../Probability/not-yet-classified/part-17/standardized-selection/standardized-value.md) under the null model in which $A$ and $B$ are independent and uniformly distributed on the subsets of $S$ of sizes $a = |A|$ and $b = |B|$, when the null variance is positive: the common length index $\mathrm{CLI}(T,A,B)$. The null variance is zero when $a = 1$ or $b = 1$.

## Depends on

None; the deterministic quantity uses only the specified finite weighted tree and tip sets.

## Proof depends on

None. The common length is defined directly from the two spanning subtrees.

## Sources

- C. Tsirogiannis and B. Sandel, *Fast computations for measures of phylogenetic beta diversity*, PLoS ONE 11(4) (2016), e0151167: "The Common Branch Length" (p. 7) and Eq. (8); the edge criterion for $T(R)$ in the proof of Theorem 4 (p. 8) and in "Computing the value of CBL for a given pair of samples" (p. 11); the relation to PhyloSor and UniFrac in the introduction (p. 2). <https://doi.org/10.1371/journal.pone.0151167> (PMCID: PMC4824508)
