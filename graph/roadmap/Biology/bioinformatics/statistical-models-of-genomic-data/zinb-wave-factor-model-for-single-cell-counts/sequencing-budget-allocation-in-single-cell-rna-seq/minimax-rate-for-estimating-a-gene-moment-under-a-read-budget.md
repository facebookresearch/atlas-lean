# Minimax rate for estimating a gene moment under a read budget

Fix an integer $k \ge 1$ and constants $0 < c_0 < 1 < c_1$. Consider one gene of the [Poisson sampling model of single-cell counts](poisson-sampling-model-of-single-cell-counts.md): for a law $P$ on $[0, 1]$ (the law of $X_{cg}$), the expression levels $X_1, \dots, X_{n_{\mathrm{cells}}}$ are independent with law $P$ and, given them, the counts $Y_1, \dots, Y_{n_{\mathrm{cells}}}$ are independent with $Y_c$ Poisson of mean $\gamma_c n_{\mathrm{reads}} X_c$, where the known size factors satisfy $c_0 < \gamma_c < c_1$. The target is $M_k(P) = \int x^k \, dP(x)$.

An *allocation* of a budget $B > 0$ is a pair of an integer $n_{\mathrm{cells}} \ge 1$ and a real $n_{\mathrm{reads}} > 0$ with $n_{\mathrm{cells}} n_{\mathrm{reads}} = B$. For an allocation, an *estimator* is a measurable function $\hat M$ of $(Y_1, \dots, Y_{n_{\mathrm{cells}}})$, which may also depend on $n_{\mathrm{reads}}$ and on the size factors, and its worst-case risk is

$$R(\hat M) = \sup_{P} \ \sup_{\gamma \in (c_0, c_1)^{n_{\mathrm{cells}}}} \mathbb{E}\big[(\hat M - M_k(P))^2\big],$$

the first supremum running over all laws $P$ on $[0, 1]$. Then:

1. **Upper bound.** For all $0 < r \le r'$ there is a constant $A$, depending only on $k, c_0, c_1, r, r'$, such that for every budget $B$ and every allocation of $B$ with $r \le n_{\mathrm{reads}} \le r'$, the [empirical Bayes moment estimator](empirical-bayes-moment-estimators-for-single-cell-counts.md) $\hat M^{\mathrm{EB}}_k = \frac{1}{n_{\mathrm{cells}}} \sum_c (Y_c)_k / (\gamma_c n_{\mathrm{reads}})^k$ satisfies $R(\hat M^{\mathrm{EB}}_k) \le A / B$.
2. **Lower bound.** There are constants $a > 0$ and $B_0$, depending only on $k$, such that for every $B \ge B_0$, every allocation of $B$ and every estimator $\hat M$, $R(\hat M) \ge a / B$.

Hence the minimax risk $\inf_{(n_{\mathrm{cells}}, n_{\mathrm{reads}})} \inf_{\hat M} R(\hat M)$, the first infimum over the allocations of $B$, is of exact order $1/B$ as $B \to \infty$, and the empirical Bayes estimator attains this order at every depth $n_{\mathrm{reads}}$ kept between two positive constants independent of $B$, that is with $n_{\mathrm{reads}}$ of order $1$ and $n_{\mathrm{cells}}$ of order $B$ (for $B \ge 1$ the allocation $n_{\mathrm{cells}} = \lfloor B \rfloor$, $n_{\mathrm{reads}} = B / \lfloor B \rfloor \in [1, 2)$ is one).

## Remarks

The source's claims beyond the statement above. The source states the same rate, with the same allocation and empirical Bayes estimator, for the first pairwise moment $\mathbb{E}[X_{cg_1} X_{cg_2}]$ (Theorem 2, Eq. (35), p. 33; Lemma 1, Eq. (48), p. 34; Lemma 5, Eq. (71), p. 38), and says that by the delta method the same order of error holds for smooth functions of the moments such as the variance, the coefficient of variation, the covariance and the Pearson correlation (Eqs. (49) to (52), p. 35). The node [optimal sequencing depth of order one read per cell per gene](optimal-sequencing-depth-of-one-read-per-cell-per-gene.md) holds these related results and the remaining cases of the source's theorem.

## Depends on

- [Poisson sampling model of single-cell counts](poisson-sampling-model-of-single-cell-counts.md)
- [Empirical Bayes moment estimators for single-cell counts](empirical-bayes-moment-estimators-for-single-cell-counts.md)

## Proof depends on

- [Empirical Bayes moment estimators are unbiased](empirical-bayes-moment-estimators-are-unbiased.md)
- [Factorial moments of the Poisson law](../../../../../Probability/distributions/discrete/poisson-laws-and-binomial-thinning/moments-kernels-and-identifiability-of-the-poiss/factorial-moments-of-the-poisson-law.md)
- [Le Cam's two-point bound with Pinsker's inequality](../../../../../Probability/statistical-estimation/minimax-lower-bounds/mul-one-sub-sqrt-kl-div-le-minimax.md)

## Informally uses

- [Tensorization of KL divergence and product Pinsker bounds](../../../../../InformationTheory/information-inequalities/kl-tensorization-and-product-conditioning/kl-tensorization-for-products.md): the lower bound applies its additivity of the divergence over the independent cells to count laws, which have infinite support.

## Sources

- M. J. Zhang, V. Ntranos, D. Tse, "Determining sequencing depth in a single-cell RNA-seq experiment", Nature Communications 11 (2020) 774, Supplementary Information, Supplementary Note 5, Theorem 2, Eqs. (34) and (39), and the big-O, big-Theta and big-Omega conventions (31) to (33), p. 33; Lemma 1, Eq. (47), p. 34; Lemma 5, Eq. (70), p. 38, where the size factors are taken equal to $1$; and Supplementary Note 7, Sections 7.1, 7.2, 7.6 and 7.7 (proofs of Theorem 2 and Lemmas 1, 5 and 6), pp. 42 and 46 to 48. The source writes the allocation as $n_{\mathrm{reads}} = \Theta(1)$, $n_{\mathrm{cells}} = \Theta(B)$ and the bounds as $O(1/B)$ and $\Omega(1/B)$; the explicit quantifiers, the supremum over the size factors and the hypothesis $c_0 < 1 < c_1$ (the source's size factors have mean $1$, Supplementary Note 1, Section 1.1) are this page's reading. <https://doi.org/10.1038/s41467-020-14482-y>.
