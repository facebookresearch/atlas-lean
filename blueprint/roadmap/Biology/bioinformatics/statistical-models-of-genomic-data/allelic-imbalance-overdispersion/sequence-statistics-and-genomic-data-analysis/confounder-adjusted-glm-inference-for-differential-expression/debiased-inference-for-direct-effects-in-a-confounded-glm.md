# Debiased inference for direct effects in a confounded GLM

**Setting.** Work in the [confounded exponential-family GLM](identifying-direct-effects-in-confounded-glms.md) $\boldsymbol\Theta = \mathbf{X}\mathbf{B}^\top + \mathbf{Z}\boldsymbol\Gamma^\top$ for an $n \times p$ expression matrix, with initial estimates $(\hat{\mathbf{B}}, \hat{\mathbf{Z}}, \hat{\boldsymbol\Gamma})$ from the projected, $\ell_1$-penalized joint likelihood and $\hat{\boldsymbol\theta}_i = \hat{\mathbf{B}}\mathbf{x}_i + \hat{\boldsymbol\Gamma}\hat{\mathbf{z}}_i$. To test the first covariate's effect $b_{j1}$ on gene $j$, define the one-step corrected estimator

$$\hat b^{\mathrm{de}}_{j1} = \hat b_{j1} + \hat{\mathbf{u}}^\top \frac{1}{n}\sum_{i=1}^n \mathbf{x}_i\big(\mathbf{y}_i - A'(\hat{\boldsymbol\theta}_i)\big)^\top \mathbf{v}_i, \qquad \mathbf{v}_i = \hat\omega_i\,\mathrm{diag}\big(A''(\hat{\boldsymbol\theta}_i)\big)^{-1}\mathcal{P}^\perp_{\hat{\boldsymbol\Gamma}}\mathbf{e}_j,$$

where $\hat{\mathbf{u}}$ minimizes $\mathbf{u}^\top\big(\frac1n\sum_i\hat\omega_i\mathbf{x}_i\mathbf{x}_i^\top\big)\mathbf{u}$ subject to $\|\frac1n\sum_i\hat\omega_i\mathbf{x}_i\mathbf{x}_i^\top\mathbf{u} - \mathbf{e}_1\|_\infty \le \lambda_n$ and $\max_i|\mathbf{x}_i^\top\mathbf{u}| \le \tau_n$, with $\lambda_n \asymp \sqrt{\log(nd)/n}$, $\tau_n \asymp \sqrt{\log n}$. The variance proxy is $\hat\sigma_j^2 = \hat{\mathbf{u}}^\top\frac1n\sum_i\hat\omega_i\mathbf{x}_i\mathbf{x}_i^\top\hat{\mathbf{u}}$.

**Hypotheses.** Assume:

- **(H1)** Assumptions 1–3 of the source, as stated on the [identification page](identifying-direct-effects-in-confounded-glms.md) (bounded natural parameters with probability tending to one, $s$-sparse columns and bounded rows of $\mathbf B^*$, $\nu$-sub-Gaussian covariates and latent factors with bounded spectra, spiked loadings $\boldsymbol\Gamma^*$ with bounded rows).
- **(H2)** (Assumption 4, identifiability of the latent factors.) With $\mathbf R\in\mathbb R^{r\times r}$ an invertible matrix of bounded operator norm such that $\mathrm{Var}(\mathbf R\mathbf z^*_1)$ and $\mathbf R^{-\top}\boldsymbol\gamma^*_1\boldsymbol\gamma^{*\top}_1\mathbf R^{-1}$ are the same diagonal matrix, there are positive numbers $c_1\le c_2$ and $1<k_1\le k_2$ such that the eigenvalues of $\mathrm{Var}(\mathbf R\mathbf z^*_1)$ satisfy $c_1\ell^{-k_1}\le\lambda_\ell\le c_2\ell^{-k_1}$ and $\lambda_\ell-\lambda_{\ell+1}\ge c_1\ell^{-k_2}$ for $\ell=1,\dots,r$, with $\lambda_{r+1}=0$.
- **(H3)** (Corollary 4.) With probability tending to one, $\min_{\{\mathbf B:\,\mathcal P_{\hat{\boldsymbol\Gamma}}\mathbf B=\mathbf 0\}}\mathcal L(\mathbf X\mathbf B^\top+\hat{\mathbf Z}\hat{\boldsymbol\Gamma}^\top)\le\mathcal L(\boldsymbol\Theta^*)$, where $\mathcal L$ is the negative log-likelihood.
- **(H4)** (Theorem 5.) $\|\mathcal P_{\boldsymbol\Gamma^*}\mathbf B^*\|_{1,1}=O(p^{k/2}\|\mathcal P_{\boldsymbol\Gamma^*}\mathbf B^*\|_F)$ for some constant $k\in[0,1)$; $n,p\to\infty$ with $\sqrt n/\log(nd)=o(p)$ and $\log p=o(n)$; and $\hat{\mathbf B}$ solves the penalized problem with $\lambda\asymp8\nu^2\log(nd)\,n^{-1/2}$.

Under (H1)–(H4), Theorem 5 of the source gives $\|\hat{\mathbf B}-\mathbf B^*\|_F=O_P(r_{n,p})$ and $\|\hat{\mathbf B}-\mathbf B^*\|_{1,1}=O_P(r'_{n,p})$ with

$$r_{n,p}=\sqrt{\frac{(sd\log^2(nd))\vee\log(np)}{n}}+\sqrt{\frac{n^{1/2}}{(n\wedge p)^{3/2}\log(nd)}}+\sqrt{\frac{sd}{n\wedge p^{1-k}}},\qquad r'_{n,p}=\sqrt{sd}\,r_{n,p}+\frac{\sqrt n}{(n\wedge p)\log(nd)}.$$

**Sample splitting and $\sigma_j$.** The data are split into $\mathcal D_1=\{(\mathbf x_i,\mathbf y_i)\}_{i=1}^n$ and an independent $\mathcal D_2=\{(\mathbf x_i,\mathbf y_i)\}_{i=n+1}^{2n}$ with latent factors $\mathbf z^*_i$; $(\hat{\mathbf B},\hat{\boldsymbol\Gamma})$ are fitted on $\mathcal D_2$ and the correction uses $\mathcal D_1$. With $\boldsymbol\epsilon_i=\mathbf y_i-A'(\boldsymbol\theta^*_i)$, the target scale is the conditional standard deviation (its closed form uses the source's premise that the $\boldsymbol\epsilon_i$ are independent of $\hat{\mathbf u}$ and of the $\mathbf v_i$, equivalently of the $\hat\omega_i$, conditionally on $\{(\mathbf x_i,\mathbf z^*_i)\}_{i=1}^n$ and $\mathcal D_2$, together with $\mathrm{Cov}(\boldsymbol\epsilon_i\mid\boldsymbol\theta^*_i)=\mathrm{diag}(A''(\boldsymbol\theta^*_i))$)

$$\sigma_j^2=\mathrm{Var}\Big(\hat{\mathbf u}^\top\frac{1}{\sqrt n}\sum_{i=1}^n\mathbf x_i\boldsymbol\epsilon_i^\top\mathbf v_i\ \Big|\ \{(\mathbf x_i,\mathbf z^*_i)\}_{i=1}^n,\ \mathcal D_2\Big)=\hat{\mathbf u}^\top\frac1n\sum_{i=1}^n\hat\omega_i^2\big(\mathbf e_j^\top\mathcal P^\perp_{\hat{\boldsymbol\Gamma}}\mathbf M_i\,\mathcal P^\perp_{\hat{\boldsymbol\Gamma}}\mathbf e_j\big)\mathbf x_i\mathbf x_i^\top\hat{\mathbf u},$$

where $\mathbf M_i=\mathrm{diag}(A''(\hat{\boldsymbol\theta}_i))^{-1}\mathrm{diag}(A''(\boldsymbol\theta^*_i))\mathrm{diag}(A''(\hat{\boldsymbol\theta}_i))^{-1}$; $\hat\sigma_j^2$ above is its plug-in proxy.

**Theorem (asymptotic normality).** Assume (H1)–(H4) and in addition (i) $n/\log(nd)=o(p^{3/2})$ and $n=o(p^{2(1-k)})$, and (ii) $\hat\omega_i=\omega(\mathbf{x}_i,\mathbf{z}_i^*,\mathcal{D}_2)$ for a real-valued function $\omega$ bounded away from $0$ and $\infty$. Then for each $j=1,\dots,p$, as $n,p\to\infty$,

$$\sqrt{n}\,\frac{\hat b^{\mathrm{de}}_{j1} - b^*_{j1}}{\sigma_j} \Rightarrow \mathcal{N}(0,1).$$

The choice $\hat\omega_i = A''(\hat\theta_{ij})$, with $\hat\theta_{ij}$ computed from $\mathcal D_2$ (the source's sample-splitting Algorithm E.2), satisfies (ii) with probability tending to one (Lemma E.3) and makes $\hat\sigma_j$ consistent for $\sigma_j$.

**Proposition (simultaneous inference).** Fix $\alpha\in(0,1)$, write $z_q=\Phi^{-1}(1-q)$ with $\Phi$ the standard normal distribution function, let $t_j = \sqrt{n}(\hat b^{\mathrm{de}}_{j1} - b^*_{j1})/\hat\sigma_j$ and $\mathcal{N}_p = \{j : b^*_{j1} = 0\}$. Under the same assumptions, as $n, p, |\mathcal{N}_p| \to \infty$,

$$\frac{1}{|\mathcal{N}_p|}\sum_{j \in \mathcal{N}_p}\mathbf{1}\{|t_j| > z_{\alpha/2}\} \xrightarrow{P} \alpha, \qquad \limsup\ \mathbb{P}\Big(\sum_{j \in \mathcal{N}_p}\mathbf{1}\{|t_j| > z_{\alpha/(2p)}\} \ge 1\Big) \le \alpha,$$

so per-gene tests have asymptotic level $\alpha$ on average over null genes and Bonferroni controls the family-wise error rate.

## Depends on

- [Identifying direct effects in confounded GLMs](identifying-direct-effects-in-confounded-glms.md)
- [Frobenius error of the joint MLE in GCATE](frobenius-error-of-the-joint-mle-in-gcate.md)
- [Operator-norm error of the estimated projection](operator-norm-error-of-the-estimated-projection.md)

## Expansion

A Taylor expansion of $A'$ at $\hat\theta_{ij}$ splits the residual $\mathbf{y}_i - A'(\hat{\boldsymbol\theta}_i)$ into stochastic error, a remaining bias linear in $\hat{\boldsymbol\theta}_i - \boldsymbol\theta^*_i$, and a quadratic remainder. The projection $\mathcal{P}^\perp_{\hat{\boldsymbol\Gamma}}$ annihilates the confounder part of the bias, the constraint on $\hat{\mathbf{u}}$ cancels the bias in $\mathbf{b}_j$ up to $\lambda_n\|\hat{\mathbf{b}}_j - \mathbf{b}^*_j\|_1$, and condition (i) makes the quadratic remainder $o_P(n^{-1/2})$; the central limit theorem then applies to the stochastic term. The many-gene regime is a blessing here: estimation errors scale with $(n \wedge p)^{-1/2}$, so more genes than samples is what makes the confounders removable. Without confounders the estimator reduces to the usual one-step score correction of a GLM, and for Gaussian outcomes with unit weights to the classical debiased lasso.

## Sources

- Jin-Hong Du, Larry Wasserman, Kathryn Roeder, "Simultaneous inference for generalized linear models with unmeasured confounders", arXiv:2309.07261 (2023): Section 3.3 (Assumption 4, Corollary 4, Theorem 5 on the estimation error of $\hat{\mathbf{B}}$ with the rates $r_{n,p}$, $r'_{n,p}$), Section 4.1 (debiased estimator (4.1), sample split and $\sigma_j^2$, optimization problem (4.4) for $\hat{\mathbf{u}}$, Theorem 6 on asymptotic normality), Section 4.2 (Proposition 7 on simultaneous inference), Appendix E (Algorithm E.2 and Lemma E.3 on the weights $\hat\omega_i$ and the consistency of $\hat\sigma_j$), numbering of v5 (2025); applied to differential expression in a lupus single-cell cohort (Section 6). <https://doi.org/10.48550/arXiv.2309.07261>
