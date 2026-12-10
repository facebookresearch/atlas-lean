# Benjamini–Hochberg on selected hypotheses at level $q|S|/M$

**Setting.** Hypotheses $H_1, \dots, H_M$ (for example, no association between the trait and SNP $j$) have P-values $p_1, \dots, p_M$; null P-values are uniform on $[0, 1]$. A data-dependent selection rule picks a subset $S = S(y) \subseteq \{1, \dots, M\}$ of representative hypotheses (in GWAS, one representative SNP per cluster of correlated SNPs), and decisions are made only for hypotheses in $S$. The selective false discovery rate is

$$\mathrm{FDR}_s = \mathbb{E}\left[ \frac{\sum_{j \in S} \mathbf{1}(H_j \text{ rejected}) \, \mathbf{1}(H_j \text{ true})}{1 \vee \sum_{j \in S} \mathbf{1}(H_j \text{ rejected})} \right].$$

**Procedure.** Apply the Benjamini–Hochberg step-up procedure to the selected P-values $\{p_j : j \in S\}$ at target level $q|S|/M$; equivalently, compare the $k$-th smallest selected P-value with $qk/M$, the same thresholds BH would use on all $M$ hypotheses.

**Theorem.** Suppose the P-values satisfy positive regression dependence on the subset of true nulls (PRDS), and the selection rule is such that the number of rejections $R_S(p_1, \dots, p_M)$ is nonincreasing in each $p_i$. Then $\mathrm{FDR}_s \le q M_0 / M \le q$, where $M_0$ is the number of true nulls.

## Remarks

The source's claims beyond the statement above. Brzyski et al. (2017), the paragraph following Theorem 1: "An example selection procedure that satisfies the assumptions of the theorem is as follows: the hypotheses $\mathcal{H}$ are separated in groups *a priori* and, from each group, $S(Y)$ selects the hypothesis with the smallest associated *P*-value. In the next section, we describe a slightly more complicated selection procedure $S(y)$ that appears appropriate for the case of GWAS, and where the separation of hypotheses into groups is data driven. While this procedure does not satisfy the assumption that the number of rejections is *always* a nonincreasing function of the *P*-values, it does do so for an overwhelming proportion of realistic *P*-value configurations, and our extensive simulations studies suggest that its use in the context of Theorem 1 still leads to FDR$_s$ control."

## Sources

- D. Brzyski, C. B. Peterson, P. Sobczyk, E. J. Candès, M. Bogdan and C. Sabatti, "Controlling the rate of GWAS false discoveries", Genetics 205 (2017), 61–75, Eq. (1), Theorem 1 and its proof in the Appendix, and Procedure 1. <https://doi.org/10.1534/genetics.116.193987> PMCID: PMC5223524.
- Y. Benjamini and D. Yekutieli, "The control of the false discovery rate in multiple testing under dependency", Annals of Statistics 29 (2001), 1165–1188. <https://doi.org/10.1214/aos/1013699998>
