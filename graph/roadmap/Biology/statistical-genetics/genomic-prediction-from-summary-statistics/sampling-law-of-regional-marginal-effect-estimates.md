# Sampling law of marginal effect estimates in a linkage-disequilibrium region

Let $X^{(l)}$ be the $M_l \times N$ matrix of standardized genotypes of the markers in a region $l$ for $N$ unrelated training individuals, let $D^{(l)} = X^{(l)} X^{(l)\prime}/N$ be the regional LD (correlation) matrix, and suppose the standardized phenotype is $Y = X^{(l)\prime}\beta^{(l)} + \varepsilon$ where $\varepsilon$ collects the contributions of all other regions and noise, with $\mathbb E(\varepsilon \mid \beta^{(l)}) = 0$ and $\operatorname{Var}(\varepsilon \mid \beta^{(l)}) = (1 - h_l^2) I_N$, $h_l^2$ being the heritability explained by region $l$. Treat $X^{(l)}$ as fixed. Then the marginal least-squares estimates $\tilde\beta^{(l)} = X^{(l)} Y / N$ satisfy

$$\mathbb E\big(\tilde\beta^{(l)} \mid \beta^{(l)}\big) = D^{(l)} \beta^{(l)}, \qquad \operatorname{Var}\big(\tilde\beta^{(l)} \mid \beta^{(l)}\big) = \frac{1 - h_l^2}{N}\, D^{(l)} .$$

If $D^{(l)}$ is invertible, the joint least-squares estimate $\hat\beta^{(l)}_{\text{joint}} = (D^{(l)})^{-1}\tilde\beta^{(l)}$ is conditionally unbiased with

$$\operatorname{Var}\big(\hat\beta^{(l)}_{\text{joint}} \mid \beta^{(l)}\big) = \frac{1 - h_l^2}{N}\, (D^{(l)})^{-1}.$$

Moreover, for all markers $j, k$ of the region,

$$\Big|\operatorname{Cov}\big(\tilde\beta^{(l)}_j, \tilde\beta^{(l)}_k \mid \beta^{(l)}\big) - \frac{D^{(l)}_{jk}}{N}\Big| \le \frac{|h_l^2|}{N}.$$

If, in addition, the conditional law of $\varepsilon$ given $\beta^{(l)}$ is $\mathcal N\big(0, (1 - h_l^2) I_N\big)$, then $\tilde\beta^{(l)} \mid \beta^{(l)} \sim \mathcal N\big(D^{(l)}\beta^{(l)}, \tfrac{1 - h_l^2}{N} D^{(l)}\big)$. Finally, for every $b \in \mathbb R^{M_l}$, adding $\mathcal N\big(0, D^{(l)}/N\big)$ noise to $D^{(l)} b$ gives the law $\mathcal N\big(D^{(l)} b, D^{(l)}/N\big)$. The bound and this last identity are derived here; the source does not state them.

Here $N \ge 1$, conditional laws are regular conditional distributions given $\beta^{(l)}$, each identity holds for almost every value of $\beta^{(l)}$, and the coordinates of $\varepsilon$ have finite conditional second moments; no condition is placed on the law of $\beta^{(l)}$.

## Remarks

The source's claims beyond the statement above. "If we assume that the heritability explained by an individual region is small, then this simplifies to $\operatorname{Var}(\tilde\beta^{(i)} \mid \beta^{(i)}) = D^{(i)}/N$. This equation is particularly useful for performing efficient simulations of effect sizes without simulating the genotypes. Given an LD matrix, $D$, we can simulate effect sizes and corresponding least-squares estimates." (Appendix A, "Posterior Mean Effects Assuming Linked Markers and an Infinitesimal Model".)

## Sources

- B. J. Vilhjálmsson, J. Yang, H. K. Finucane, et al., "Modeling Linkage Disequilibrium Increases Accuracy of Polygenic Risk Scores", American Journal of Human Genetics 97 (2015), 576–592, <https://doi.org/10.1016/j.ajhg.2015.09.001> (PMC4596916). Appendix A.
