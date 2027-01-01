# Sex-stratified equivalence and single-variant power loss in multilocus X-chromosome association tests

**Setting.** For $n_f$ females and $n_m$ males let $Y=(Y_f,Y_m)$ be the responses, $X_f,X_m$ the two blocks of $p$ genetic covariates coding $k$ X-chromosomal variants, and $S$ the indicator of male sex. The matrices can be arbitrary real matrices with $p$ columns; no particular encoding of the $k$ variants is required. Consider the generalised linear model

$$\mathcal M:\quad g(\mathbb E Y)=\beta_0+\beta_S S+X\boldsymbol\beta_1+(XS)\boldsymbol\beta_2,\qquad X=\begin{pmatrix}X_f\\X_m\end{pmatrix},\quad XS=\begin{pmatrix}0\\X_m\end{pmatrix}.$$

The stratified models for $s=f,m$ are $g(\mathbb E Y_s)=\beta_{0,s}+X_s\boldsymbol\beta_s$. In each sex, for every predictor in its domain, the response has a nonnegative measurable probability density relative to a fixed σ-finite measure. Each coordinate is integrable and applying the same link $g$ to its mean gives the corresponding predictor coordinate. The sexes are independent, with product likelihood on the product predictor domain.

Choose any full and intercept-only maximum likelihood fits of positive likelihood in each sex. Write $T$ for the triple of Wald, score and likelihood-ratio statistics. For estimated slopes $b$, the Wald statistic is $b^T C^{-1}b$, with $C$ the slope block of inverse Fisher information at the full fit. The score statistic is $u^T I^{-1}u$ for the full score $u$ and Fisher information $I$ at the restricted fit. The third statistic is twice the difference of maximized log likelihoods, full minus restricted. The score is the log-density gradient and information its second moment matrix. Singular inverses, undefined gradients or integrals, and the logarithm at zero are set to zero. Empty samples and zero covariates are allowed; the assertion about fits applies only when the indicated fits exist.

**Theorem 1 (stratified equivalence).** The Wald, score and likelihood-ratio tests of $H_0:\boldsymbol\beta_1=\boldsymbol\beta_2=0$ in $\mathcal M$ coincide with those of $H_0:\boldsymbol\beta_f=\boldsymbol\beta_m=0$ in the pair of sex-stratified models. More precisely, the separate fits put together maximize the joint likelihood in stratified coordinates. In interaction coordinates use the female intercept and slopes for the main effects and male minus female values for the sex effects. Even if each genetic column in each sex is multiplied by a nonzero factor, using slopes divided by their factors before taking these coordinates gives full and restricted maxima in $\mathcal M$ with the same $T$ as in the original stratified pair.

At regular fits $T=T_f+T_m$ for the two separately computed triples. Regularity here means that at both fits in each sex the density is differentiable in the coefficients at the observation and almost surely under the fitted law, and the score is centered and square-integrable with nonsingular information.

For the X-inactivation coding change that scales all dosages within each sex by a common nonzero factor, possibly different between sexes, the separate quadratic score tests can also be combined without changing the result. Specifically, let $v_s(z)$ denote the genetic score vector at the fixed restricted fit for a response $z$ in sex $s$. For any fixed real $p\times p$ matrix $K_s$, put $Q_s(z)=v_s(z)^T K_s v_s(z)$. Both sets $\{z:Q_s(z)\ge Q_s(y_s)\}$ at the observations $y_s$ are invariant. This is invariance of calibrated tails for squared burden, SKAT-type and related scores, not of raw quadratic forms.

**Theorem 2 (single-variant power loss from misspecified X-inactivation).** In the power comparison for one additive variant with effect $\beta_A$, the correct and wrong coding reference laws are noncentral $\chi^2_1$ with noncentralities $c_1\beta_A^2$ and $c_2\beta_A^2$, where $c_1>c_2>0$. Write $P(x,1,\nu)$ for the CDF at $x$ of the square of a $N(\sqrt\nu,1)$ variable. Write $\chi^2_{1,\alpha}$ and $z_\alpha$ for the upper $\alpha$-quantiles of the central $\chi^2_1$ law and the standard normal law with CDF $\Phi$, respectively.

For any $c_2<a<c_1$, the level $2(1-\Phi(\sqrt a\,|\beta_A|))$ lies in $(0,1)$ and satisfies $z_{\alpha/2}=\sqrt a\,|\beta_A|$ for every nonzero $\beta_A$. For any level function $\alpha=\alpha(\beta_A)$ with these properties away from zero, the power loss satisfies

$$P(\chi^2_{1,\alpha},1,c_2\beta_A^2)-P(\chi^2_{1,\alpha},1,c_1\beta_A^2)\longrightarrow 1\qquad (|\beta_A|\to\infty).$$

The multi-variant power-loss claim (Theorem 3 of arXiv:2511.18948 (not read; unverified)) is outside this statement.

## Related tests

- [Wald's test](../../../../Probability/hypothesis-testing/score-wald-and-likelihood-ratio-tests/tendsto-in-distribution-wald-statistic.md)
- [Rao's score test, known information](../../../../Probability/hypothesis-testing/score-wald-and-likelihood-ratio-tests/tendsto-in-distribution-score-statistic.md)
- [Wilks' theorem (simple null)](../../../../Probability/hypothesis-testing/score-wald-and-likelihood-ratio-tests/tendsto-in-distribution-two-mul-log-like.md)

## Sources

- Ruilin Bai and Bo Chen, *X-chromosome multilocus association studies for common and rare variants*, J. Comput. Biol. (2026, published online 12 November 2026). <https://doi.org/10.1177/15578666261502459> Section 3 (Theorem 1, proof in Appendix A), Section 4 (Lemma 1 and Theorem 2), numbering of the preprint arXiv:2511.18948 (not read; unverified). The general rescalings, tail-set formulation and conventions at singular fits are formal details derived here.
