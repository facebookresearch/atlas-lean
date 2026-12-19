# Effective sample size as inverse Simpson diversity of the normalized weights

Let $w_0,\dots,w_{k-1}$ be nonnegative real numbers with
$S=\sum_{i<k}w_i>0$ (so $k\ge1$). Put $p_i=w_i/S$, so that $p_i\ge0$ and
$\sum_{i<k}p_i=1$. Then

$$\frac{S^2}{\sum_{i<k}w_i^2}=\Big(\sum_{i<k}p_i^2\Big)^{-1},$$

the inverse Simpson index of $p$. Both sums of squares are positive because
some weight is positive.

## Depends on

- [Inverse Simpson index](../../../../Biology/bioinformatics/sequencing-and-genome-assembly/variant-edges-in-bidirected-pangenome-graphs/metagenomics-pan-genomes-and-variant-calling/community-diversity-and-dissimilarity-indices/inverse-simpson-index.md)

## Proof depends on

None.

## Sources

- ATLAS, [`Domains.Biology.Phylogenetics.OnlineSMC.effectiveSampleSize_eq_inverseSimpson`](https://github.com/facebookresearch/atlas-lean/blob/6d98c84f17f62e9f402040ac96fee5ca17961253/library/Domains/Biology/Phylogenetics/OnlinePhylogeneticSMC.lean#L61-L71), which states this identity for the resampling probabilities $(w_i/S)_{i<k}$.
