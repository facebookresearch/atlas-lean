# Transfer-learning update of a polygenic score

Let $G$ be a real $N\times M$ genotype matrix, $C$ a covariate matrix, and $Y=G\beta^{\mathrm{true}}+C\gamma+\varepsilon$ a phenotype vector with $\beta^{\mathrm{true}}=\beta^{\mathrm{pre}}+\tau$. The initial effects $\beta^{\mathrm{pre}}$ come from a [source polygenic score](prsmodel.md). The training size $N$, marker count $M$, validation size and reference panel size are positive; the same covariate column is all ones in the training and validation matrices. The covariate effect $\gamma$ stays fixed.

Write $s=G^\top Y$, $A=G^\top G$ and $q=G^\top C\gamma$. The derivative of $\lVert Y-G\beta-C\gamma\rVert^2$ with respect to coordinate $\beta_j$, holding the others fixed, is $-2(s-A\beta-q)_j$. The cross-product vector $s$ is the vector of marginal effect estimates multiplied coordinatewise by the diagonal of $A$, with the usual Lean zero-division convention for a zero column.

The wanted statement specifies simultaneous iterations: from $\beta^{(0)}=\beta^{\mathrm{pre}}$, the full update is $\beta^{(r+1)}=\beta^{(r)}+\alpha(s-A\beta^{(r)}-q)$ for any real $\alpha$ and natural $r$. In the block iteration, replace $A$ by the matrix obtained by setting all cross-block entries to zero. The blocked and full iterates agree at every step if all cross-block entries of $A$ already vanish.

For any supplied cross-products, Gram matrix and start vector, take a nonempty finite grid of pairs $(\alpha,r)$, each with $\alpha>0$ and a natural stopping count $r$. Each pair yields an iterate. A chosen pair maximizes the supplied validation accuracy of those iterates, computed from the validation covariates, outcomes and genotype-matrix predictions. It returns that iterate $\beta_{\mathrm{TL}}$ and the score $x^\top\beta_{\mathrm{TL}}$ at each vector $x$. Ties are unspecified. This chooses among the candidates rather than claiming a minimum of the training loss.

For the summary iteration from $\beta^{\mathrm{pre}}$, use the supplied target and covariate cross-products and the within-block part of $(N/n)R^\top R$, where $R$ has $n>0$ reference genotypes with the matching coding and scale. When the supplied target cross-product, full reference Gram and covariate cross-product equal $s,A,q$ respectively, the summary and blocked iterates agree at every step. No statistical accuracy guarantee for estimated inputs is asserted.

For two source effect vectors $\beta_1,\beta_2$ and $\pi\in[0,1]$, the score of $\pi\beta_1+(1-\pi)\beta_2$ is $\pi x^\top\beta_1+(1-\pi)x^\top\beta_2$. The blocked iteration can also start from this mixture instead of $\beta^{\mathrm{pre}}$.

## Sources

- Z. Zhao et al., *The construction of cross-population polygenic risk scores using transfer learning*, Am. J. Hum. Genet. 109 (2022). <https://doi.org/10.1016/j.ajhg.2022.09.010> (PMCID: PMC9674947), Material and methods, “Transfer learning (TL-PRS) using single-ancestry GWAS summary statistics” (Equation 1 and validation-based stopping) and “Combining multiple GWAS summary statistics from different ancestries” (mixing). The wanted statement also specifies the algebraic agreement of the full, blocked and summary iterates under its exact conditions; the source does not state those identities.
