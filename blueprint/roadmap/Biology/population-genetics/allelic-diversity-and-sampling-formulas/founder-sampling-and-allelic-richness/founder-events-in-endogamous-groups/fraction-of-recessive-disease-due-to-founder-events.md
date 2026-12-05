# Fraction of recessive disease due to founder events

Let $\mu$ be a probability measure on a measurable space $\Omega$ of outcomes for the two alleles that one individual of an endogamous group carries at a locus. Assume:

- $C$, the event that the two alleles coalesce within the last few generations because the parents are related, is measurable, with $\mu(C) = F$ (Wright's fixation index from consanguinity);
- $B$ is the event that they coalesce more recently than a reference event (in the source, the mixture of the ancestral populations of the group) because of a founder event specific to the group, which happens otherwise with probability $D$: $\mu(C^c \cap B) = D\,\mu(C^c)$;
- $K$, the event that the individual is a case of a recessive disease, is measurable, and cases arise from homozygosity for alleles identical by descent through one of these two routes, $K \subseteq C \cup (C^c \cap B)$, with the same probability $q \ne 0$ through either route: $\mu(K \cap C) = q\,\mu(C)$ and $\mu(K \cap C^c \cap B) = q\,\mu(C^c \cap B)$.

Then the fraction of the cases attributable to founder events rather than consanguinity, the conditional probability $\mu(C^c \cap B \mid K)$, is

$$\frac{D(1 - F)}{F + D(1 - F)} .$$

If $F + D(1 - F) = 0$, then $\mu(K) = 0$ and both sides are $0$, with the conventions that a conditional probability given an event of probability $0$ is $0$ and that $x / 0 = 0$.

## Remarks

In the source (Reich, Thangaraj, Patterson, Price and Singh, footnote ‡ to Table 2 (†† in the author manuscript, PMC2842210)), the two alleles coalesce with probability $F$ through consanguinity and with probability $(1 - F)D$ through a founder event more recent than the mixture of the ancestral populations, and the fraction of recessive diseases due to founder events is estimated as $D(1 - F)/(F + D(1 - F))$. The source leaves implicit that identity by descent through either route produces a case with the same probability; the statement above assumes it, as $q$.

The estimate of $D$ comes from the group-specific drift fitted in an admixture model whose $f$-statistics are corrected for inbreeding (Table 2, footnote *). The source finds that many Indian groups descend from strong founder events, which in nine of the fifteen groups it assesses give a higher probability of recessive disease than consanguinity, and concludes that recessive diseases should be identified, and their causal genes mapped, in these groups (the discussion of Table 2 and the paper's closing paragraph).

## Expansion

The two routes to recent identity are disjoint: consanguinity contributes probability $F$, and founder-event identity requires first escaping consanguinity (probability $1 - F$) and then coalescing in the founder bottleneck (probability $D$). A case arises through either route with the same probability $q$, so $\mu(K) = q\,(F + D(1 - F))$ and $\mu(K \cap C^c \cap B) = q\,D(1 - F)$, and conditioning on a case gives the ratio, as $q \ne 0$. Without the equal case rates the fraction can differ: with $F = 1/10$ and $D = 1/3$, a case probability $1$ through consanguinity and $1/6$ through the founder event make the founder event account for $1/3$ of the cases, not $3/4$.

## Sources

- D. Reich, K. Thangaraj, N. Patterson, A. L. Price and L. Singh, "Reconstructing Indian population history", *Nature* 461 (2009), 489–494, footnote ‡ to Table 2 (fraction of recessive diseases due to founder events), footnote * to Table 2 (estimate of $D$), the discussion of Table 2 and the paper's closing paragraph, <https://doi.org/10.1038/nature08365> (PMC2842210).
