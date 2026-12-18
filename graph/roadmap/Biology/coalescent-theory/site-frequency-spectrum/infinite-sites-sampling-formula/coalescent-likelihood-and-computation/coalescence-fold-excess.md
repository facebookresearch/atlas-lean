# Fold excess of coalescences in sampled trees

Fix a time interval $i$ measured backward from the present and integers $R,M\ge 1$. For replicate $r\in\{1,\ldots,R\}$, let $a_{i,r}$ count the lineage mergers occurring in interval $i$ in the true tree at the focal site, and let $a_{i,r}^{(m)}$ count them in the $m$-th tree sampled at that site for the same replicate, for $m\in\{1,\ldots,M\}$. When $\sum_{r=1}^{R}a_{i,r}>0$, the fold excess in interval $i$ is the ratio of the pooled sampled count averaged over the $M$ draws per replicate to the pooled true count:

$$
e_i=\frac{M^{-1}\sum_{r=1}^{R}\sum_{m=1}^{M}a_{i,r}^{(m)}}{\sum_{r=1}^{R}a_{i,r}}.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- A. J. Stern, P. R. Wilton and R. Nielsen, An approximate full-likelihood method for inferring selection and allele frequency trajectories from DNA sequence data, PLoS Genet. 15 (2019), e1008384, doi:10.1371/journal.pgen.1008384, Supplementary Fig. S5 caption, pp. 26–27.
