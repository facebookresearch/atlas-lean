# Operator-norm error of the estimated projection

The GCATE procedure handles a confounded exponential-family GLM. It estimates the column space of the confounder loadings $\boldsymbol\Gamma$ from the joint maximum-likelihood fit, by a singular value decomposition. This page asks how close the projection onto the estimated column space is to the true projection in operator norm.

**Model.** For $n$ samples and $p$ genes, the entries $y_{ij}$ of the expression matrix $\mathbf{Y} \in \mathbb{R}^{n\times p}$ are conditionally independent given natural parameters $\theta_{ij}$, from a regular one-parameter exponential family,

$$p(y_{ij} \mid \theta_{ij}) = h(y_{ij})\exp\big(y_{ij}\theta_{ij} - A(\theta_{ij})\big),$$

with $A$ strictly convex and three times continuously differentiable (Gaussian, Poisson, binomial and negative binomial with known dispersion are covered). The natural parameters depend linearly on observed covariates, the rows $\mathbf{x}_i^\top$ of the design matrix $\mathbf{X} \in \mathbb{R}^{n\times d}$, and on unmeasured confounders, the rows of $\mathbf{Z} \in \mathbb{R}^{n\times r}$:

$$\boldsymbol{\Theta} = (\theta_{ij}) = \mathbf{X}\mathbf{B}^\top + \mathbf{Z}\boldsymbol{\Gamma}^\top, \qquad \mathbf{B} \in \mathbb{R}^{p \times d},\ \boldsymbol{\Gamma} \in \mathbb{R}^{p \times r}.$$

An asterisk marks the true values: $\boldsymbol\Theta^* = \mathbf{X}\mathbf{B}^{*\top} + \mathbf{Z}^*\boldsymbol\Gamma^{*\top}$ is the truth. With $\mathbf{D}^* = \mathbb{E}[\mathbf{z}\mathbf{x}^\top]\mathbb{E}[\mathbf{x}\mathbf{x}^\top]^{-1}$ for the covariate vector $\mathbf{x}$ and confounder vector $\mathbf{z}$ of one sample, the latent factors $\mathbf{W}^* = \mathbf{Z}^* - \mathbf{X}\mathbf{D}^{*\top}$, with rows $\mathbf{w}_i^\top$, are uncorrelated with the covariates. The likelihood of $\boldsymbol\Theta$ is $\prod_{i,j} p(y_{ij} \mid \theta_{ij})$, and $\mathcal{P}_{\mathbf{X}}$ is the orthogonal projection onto the column space of $\mathbf{X}$. For a $p\times r$ matrix $\mathbf{G}$ of rank $r$, $\mathcal{P}_{\mathbf{G}} = \mathbf{G}(\mathbf{G}^\top\mathbf{G})^{-1}\mathbf{G}^\top$ is the orthogonal projection onto its column space.

**Estimation (GCATE steps 1 and 2).** (1) Fit the joint maximum likelihood $\hat{\boldsymbol\Theta}_0 = \mathbf{X}\hat{\mathbf{F}}^\top + \hat{\mathbf{W}}_0\hat{\boldsymbol\Gamma}_0^\top$, with $\hat{\mathbf{F}} \in \mathbb{R}^{p\times d}$, $\hat{\mathbf{W}}_0 \in \mathbb{R}^{n\times r}$ and $\hat{\boldsymbol\Gamma}_0 \in \mathbb{R}^{p\times r}$, under $\mathcal{P}_{\mathbf{X}}\mathbf{W} = \mathbf{0}$. (2) Take $\hat{\boldsymbol\Gamma} = \sqrt{p}\,\mathbf{V}\boldsymbol\Sigma^{1/2}$ from the SVD $\hat{\mathbf{W}}_0\hat{\boldsymbol\Gamma}_0^\top = \sqrt{np}\,\mathbf{U}\boldsymbol\Sigma\mathbf{V}^\top$. Here $\mathbf{U} \in \mathbb{R}^{n\times r}$ and $\mathbf{V} \in \mathbb{R}^{p\times r}$ have orthonormal columns, and $\boldsymbol\Sigma$ is the $r\times r$ diagonal matrix of singular values.

**Assumptions.** For some constant $C>1$: (Assumption 1) $\boldsymbol\Theta^*$ has entries in a bounded set $[-C,C]$ (in $[-C,-1/C]$ for the negative binomial) with probability tending to one, every column of $\mathbf B^*$ is $s$-sparse (has at most $s$ nonzero entries), and $\max_j\|\mathbf b^*_j\|_2\le C$ for the rows $\mathbf b^*_j$ of $\mathbf B^*$; (Assumption 2) the covariate vectors $\mathbf{x}_i$ are i.i.d. sub-Gaussian with second moment $\boldsymbol\Sigma_x = \mathbb{E}[\mathbf{x}_i\mathbf{x}_i^\top]$ satisfying $C^{-1}\le\lambda_d(\boldsymbol\Sigma_x)\le\lambda_1(\boldsymbol\Sigma_x)\le C$; (Assumption 3) the latent factors $\mathbf w_i$ are i.i.d. sub-Gaussian with zero mean and covariance $\boldsymbol\Sigma_w$ satisfying $C^{-1}\le\lambda_r(\boldsymbol\Sigma_w)\le\lambda_1(\boldsymbol\Sigma_w)\le C$, and the loadings satisfy $C^{-1}\le\lambda_r(p^{-1}\boldsymbol\Gamma^*\boldsymbol\Gamma^{*\top})\le C$ and $\max_j\|\boldsymbol\gamma^*_j\|_2\le C$ for the rows $\boldsymbol\gamma^*_j$ of $\boldsymbol\Gamma^*$. Here $\lambda_k(\cdot)$ is the $k$-th largest eigenvalue and $\|\cdot\|_2$ the Euclidean norm.

**Notation.** $\|\cdot\|_{\mathrm{op}}$ is the operator norm (largest singular value) and $n \wedge p = \min(n,p)$. $O_P(a_{n,p})$ is a term whose ratio to $a_{n,p}$ stays bounded in probability as $n, p \to \infty$.

**Theorem.** Under Assumptions 1–3, when $\hat{\boldsymbol\Theta}_0$ has likelihood at least that of the truth,

$$\|\mathcal{P}_{\hat{\boldsymbol\Gamma}} - \mathcal{P}_{\boldsymbol\Gamma^*}\|_{\mathrm{op}} = O_P\big((n \wedge p)^{-1/2}\big).$$

## Sources

- Jin-Hong Du, Larry Wasserman, Kathryn Roeder, "Simultaneous inference for generalized linear models with unmeasured confounders", arXiv:2309.07261 (2023): Section 3, theorem on the estimation error of the projection $\mathcal{P}_{\hat{\boldsymbol\Gamma}}$. <https://doi.org/10.48550/arXiv.2309.07261>
