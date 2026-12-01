# Compatibility of local zero-inflated negative binomial conditionals requires competitive interactions

**Model.** Let $X_{is}$ be the count (for example the UMI count of gene $s \in V = \{1,\dots,p\}$ in cell $i$). A ZINB graphical model specifies, for every gene $s$ and conditioning set $K \subseteq V$, a zero-inflated negative binomial conditional law

$$f(x_{is} \mid \mathbf{x}_{i,K\setminus\{s\}}) = \pi_{is|K}\,\delta_0(x_{is}) + (1-\pi_{is|K})\,f_{\rm NB}(x_{is};\mu_{is|K},\theta_s),$$

with a log link for the NB mean and a logit link for the non-dropout probability:

$$\ln\mu_{is|K} = \nu^\mu_{s|K} + \sum_{t\in K\setminus\{s\}}\beta^\mu_{st|K}x_{it},\qquad \operatorname{logit}(1-\pi_{is|K}) = \nu^\pi_{s|K} + \sum_{t\in K\setminus\{s\}}\beta^\pi_{st|K}x_{it}.$$

Here $\theta_s$ is the inverse dispersion. An edge $s - t$ is absent exactly when $\beta^\mu_{st|K} = \beta^\mu_{ts|K} = \beta^\pi_{st|K} = \beta^\pi_{ts|K} = 0$ for all $K$. Taking $\pi \equiv 0$ gives NB models, and letting $\theta_s\to\infty$ gives Poisson graphical models.

**Theorem (necessary condition).** Let $\mathbf{X}_V = (X_1,\dots,X_p)$ have support $\mathcal{X}_V$, and suppose univariate conditional probability mass functions of the above ZINB form are given. If a joint distribution with exactly these conditionals exists, then $\theta_s$ is constant for every $s\in V$ and all mean-regression coefficients are non-positive, $\beta^\mu_{st|K}\le 0$ for every $K\subseteq V$.

The source's Theorem 1 states an "if and only if" with "negative" coefficients. Strict negativity cannot be necessary: two independent ZINB counts have conditionals of this form with every $\beta^\mu_{st|K}=0$ (a missing edge) and their product as a joint law. The converse fails for finite $\theta_s$. Take $p=2$ and write $\mu_1(x_2)=e^{\nu^\mu_1+\beta^\mu_{12}x_2}$. For $x_1\ge1$ the ratio $f(x_1\mid x_2)/f(1\mid x_2)$ does not involve the zero-inflation weight, and its logarithm is $c(x_1)+(x_1-1)\,g(x_2)$ with $g(x_2)=\ln\mu_1(x_2)-\ln\big(\theta_1+\mu_1(x_2)\big)$. A joint law makes the mixed difference $\ln p(x_1,x_2)-\ln p(1,x_2)-\ln p(x_1,1)+\ln p(1,1)$ equal both to $(x_1-1)\big(g(x_2)-g(1)\big)$ and to the analogous expression with the two genes exchanged; taking $x_1=2$ shows that $g$ is affine on $\{1,2,\dots\}$. Since $x\mapsto\ln\big(\theta_1+e^{\nu+\beta x}\big)$ is strictly convex when $\beta\ne0$ and $\theta_1<\infty$, this forces $\beta^\mu_{12}=0$. So for finite inverse dispersions compatible conditionals have vanishing mean coefficients, and conditionals with $\beta^\mu_{12}=\beta^\mu_{21}<0$ admit no joint law. Sufficiency of symmetric non-positive coefficients holds in the Poisson limit $\theta_s\to\infty$ without zero inflation, Besag's auto-Poisson model.

So a proper joint ZINB Markov random field can encode only competitive (non-positive) dependencies in the means, and none at all when the inverse dispersions are finite. This is the count-data analogue of Besag's restriction for auto-Poisson models.

## Expansion

The proof follows Besag's analysis of auto-models. Compatible conditionals determine the joint law up to normalization through ratios of conditionals, and the resulting kernel must be summable over $\mathbb{N}^p$. Intuitively, a positive interaction in the log-mean lets counts reinforce each other without bound, so the normalizing sum diverges, as for the auto-Poisson model. Since gene networks contain positive associations, the paper does not use a joint likelihood. It learns the graph by neighbourhood selection with the PC-stable algorithm, testing $H_0: \beta^\mu_{st|K} = \beta^\pi_{st|K} = 0$ with the deviance $D_{s|K} = 2(\hat\ell_s - \hat\ell_s^0)$, which is asymptotically $\chi^2_2$, and treats the product of conditionals as a pseudo-likelihood.

## Sources

- T. K. H. Nguyen, K. Van den Berge, M. Chiogna and D. Risso, "Structure learning for zero-inflated counts, with an application to single-cell RNA sequencing data", arXiv:2011.12044 (2020), Section 3 (model specification, Theorem 1) and Section 4 (structure learning), <https://doi.org/10.48550/arXiv.2011.12044>.
