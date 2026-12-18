# Community distance

Let $T$ be a finite rooted tree with positive edge weights $w_e$ and tip (leaf) set $S$. For tips $u, v$ let $\mathrm{cost}(u,v)$ be the total weight of the edges on the path between them, and $\mathrm{cost}(u,u) = 0$. For nonempty tip samples $A, B \subseteq S$ with $|A| = a$ and $|B| = b$, the **community distance** is

$$\mathrm{CD}(T,A,B) = \frac{1}{ab}\sum_{u\in A}\sum_{v \in B}\mathrm{cost}(u,v),$$

the mean cost of the $ab$ paths from a tip of $A$ to a tip of $B$. The two samples may differ in size and may overlap.

## Remarks

**The source's claims beyond the statement above.** C. Tsirogiannis and B. Sandel (2016), "The Community Distance".

C. Tsirogiannis and B. Sandel (2016), "The β Net Relatedness Index": $\mathrm{NRI}_\beta(T,A,B) = (CD(T,A,B) - ECD(T,a,b))/sdCD(T,a,b)$, its Equation (1).

## Related topics

- [Moments of the phylogenetic mean pairwise distance](../moments-of-the-phylogenetic-mean-pairwise-distance/README.md)
- [Standardized Value](../../../../Probability/not-yet-classified/part-17/standardized-selection/standardized-value.md)

## Sources

- C. Tsirogiannis and B. Sandel, *Fast computations for measures of phylogenetic beta diversity*, PLoS ONE 11(4) (2016), e0151167: "The Community Distance" (p. 4, unnumbered display) and "The β Net Relatedness Index" (Eq. (1)). <https://doi.org/10.1371/journal.pone.0151167> (PMCID: PMC4824508)
