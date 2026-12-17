# Conditional conversion-count law in ClonalOrigin

For a ClonalOrigin graph $(C,R)$, let $T$ be the sum of the lengths of the finite tree edges of $C$, excluding the semi-infinite root edge. Each finite edge length is the older endpoint age minus the younger one. With a single sample there are no finite edges, so $T=0$. Let $\rho\ge 0$ be the conversion rate per site per unit time and $\delta\ge 1$ the expected conversion tract length in sites, both finite. Conditional on $C$, the loci and their lengths, and these parameters, the model assigns the count $M=|R|$ a Poisson law with mean

$$
\lambda=\rho T\sum_{b\in B}(L_b+\delta-1).
$$

For $\lambda>0$, the probability of $M=m$ is $e^{-\lambda}\lambda^m/m!$ for each integer $m\ge 0$. For $\lambda=0$, the count is zero almost surely.

## Depends on

- [ClonalOrigin graphs as clonal frames with conversions](clonalorigin-graph-state.md)

## Proof depends on

None.

## Sources

- T. G. Vaughan, D. Welch, A. J. Drummond, P. J. Biggs, T. George and N. P. French, "Inferring Ancestral Recombination Graphs from Bacterial Genomic Data", Genetics 205 (2017), 857–870, doi:10.1534/genetics.116.193425, Materials and Methods, The ClonalOrigin genealogical model, conversion-count law between equations (1) and (2).
