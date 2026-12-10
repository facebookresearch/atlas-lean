# Wrong X-inactivation coding can lose all power

This page looks at a single X-chromosomal variant tested with a one-degree-of-freedom additive test. It compares the power of that test under the correct X-inactivation coding of female genotypes with its power under the wrong coding. It asks how large the resulting power loss can be when the significance level is chosen freely.

**Setting.** Take one X-chromosomal variant observed in females and males with responses $Y$. Let $S$ be the sex indicator, $0$ for females and $1$ for males. Consider the additive generalised linear model with link $g$

$$g(\mathbb{E}Y) = \beta_0 + \beta_S S + \beta_A G_A,$$

where $\mathbb{E}Y$ is the mean of $Y$, $\beta_0$ and $\beta_S$ are scalar parameters, and $\beta_A$ is the additive effect of the variant.

The additive coding $G_A$ codes the male genotypes $r, R$ as $0, 1$. It codes the female genotypes $rr, rR, RR$ as $0, 0.5, 1$ if the variant is X-inactivated and as $0, 1, 2$ if it is not. This choice is the X-inactivation coding. The coding is correct when it matches the variant's true X-inactivation status and wrong otherwise.

The 1-df statistic is the test statistic, with one degree of freedom, for the null hypothesis $H_0: \beta_A = 0$ in this model. At level $\alpha$, the test rejects when the statistic exceeds $\chi^2_{1,\alpha}$.

Let $P(x,d,\nu)$ be the CDF at $x$ of the noncentral $\chi^2$ distribution with $d$ degrees of freedom and noncentrality $\nu$. Let $\chi^2_{d,\alpha}$ be its upper $\alpha$-quantile under $\nu = 0$, and let $z_\alpha$ be the upper $\alpha$-quantile of $N(0,1)$, so that $z_{\alpha/2}$ is its upper $\alpha/2$-quantile. With these definitions, $P(\chi^2_{1,\alpha}, 1, \nu)$ is the probability that the test does not reject when the noncentrality is $\nu$. The constants $c_1$ and $c_2$ are the factors in the noncentralities given below.

**Theorem.** For one additive variant with effect $\beta_A$, by the source's Lemma 1 the 1-df statistic is noncentral $\chi^2$ with noncentrality $c_1\beta_A^2$ under the correct X-inactivation coding and $c_2\beta_A^2$ under the wrong one, where $c_1 > c_2 > 0$. For any $a \in (c_2,c_1)$, choosing the level so that $z_{\alpha/2} = \sqrt{a}\,|\beta_A|$ gives

$$P(\chi^2_{1,\alpha}, 1, c_2\beta_A^2) - P(\chi^2_{1,\alpha}, 1, c_1\beta_A^2) \to 1 \qquad (|\beta_A| \to \infty),$$

so the misspecified test can lose essentially all power.

## Depends on

None.

## Proof depends on

None.

## Expansion

The theorem compares noncentral $\chi^2_1$ tails. A threshold placed between the two noncentrality parameters makes one test reject with probability tending to one and the other with probability tending to zero.

## Remarks

The source's Lemma 1 and the sentence that follows it (Section 4.1):

- "Let $W_{A}$ be the test statistic for testing $\beta_{A}=0$ following $\chi^{2}(1)$ distribution under $H_{0}$. Then under $H_{1}$, it will follow non-central chi-squared distribution with non-centrality parameter $ncp_{A,I}$ and $ncp_{A,N}$ under XCI and no XCI genotype codings respectively, where $ncp_{A,N}<ncp_{A,I}$ and both ncps $\propto\beta_{A}^{2}$."
- "For $k=1$ variant, $ncp\propto\beta_{A}^{2}$, and we let $ncp_{A}=c_{1}\beta_{A}^{2}$ under correctly specified XCI status, and $ncp_{A}=c_{2}\beta_{A}^{2}$ if XCI status is misspecified so that $c_{1}>c_{2}>0$."

## Sources

- Ruilin Bai and Bo Chen, *X-chromosome multilocus association studies for common and rare variants*, J. Comput. Biol. (2026, published online 12 November 2026). <https://doi.org/10.1177/15578666261502459> Section 4.1, Theorem 2 (proof in Supplementary Appendix B). Locators use the numbering of the preprint arXiv:2511.18948.
