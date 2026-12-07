# Identifying direct effects in confounded GLMs

Gene expression can follow an exponential-family GLM whose natural parameters depend on observed covariates and on unmeasured confounders. Then a regression on the covariates alone gives a confounded coefficient. This page asks when the direct effect $\mathbf{B}$ can still be recovered from population moments as the number of genes grows.

**Model.** For $p$ genes, the expression vector $\mathbf{y} \in \mathbb{R}^p$ has conditionally independent entries from a regular one-parameter exponential family,

$$p(y_j \mid \theta_j) = h(y_j)\exp\big(y_j\theta_j - A(\theta_j)\big),$$

with $A$ strictly convex and three times continuously differentiable (Gaussian, Poisson, binomial and negative binomial with known dispersion are covered). The natural parameters depend linearly on observed covariates $\mathbf{x} \in \mathbb{R}^d$ (e.g. case/control status) and unmeasured confounders $\mathbf{z} \in \mathbb{R}^r$:

$$\boldsymbol{\theta} = \mathbf{B}\mathbf{x} + \boldsymbol{\Gamma}\mathbf{z}, \qquad \mathbf{B} \in \mathbb{R}^{p \times d},\ \boldsymbol{\Gamma} \in \mathbb{R}^{p \times r},$$

with $p \gg d, r$. Writing $\mathbf{D} = \mathbb{E}[\mathbf{z}\mathbf{x}^\top]\mathbb{E}[\mathbf{x}\mathbf{x}^\top]^{-1}$ and $\mathbf{w} = \mathbf{z} - \mathbf{D}\mathbf{x}$ gives $\boldsymbol{\theta} = (\mathbf{B} + \boldsymbol{\Gamma}\mathbf{D})\mathbf{x} + \boldsymbol{\Gamma}\mathbf{w}$: regressing on $\mathbf{x}$ alone recovers the confounded coefficient $\mathbf{B} + \boldsymbol{\Gamma}\mathbf{D}$, not the direct effect $\mathbf{B}$. Let $\boldsymbol{\Sigma}_w = \mathrm{Cov}(\mathbf{w})$ and $\mathcal{P}_{\boldsymbol\Gamma} = \boldsymbol\Gamma(\boldsymbol\Gamma^\top\boldsymbol\Gamma)^{-1}\boldsymbol\Gamma^\top$ the orthogonal projection onto the column space of $\boldsymbol{\Gamma}$, with $\mathcal{P}^\perp_{\boldsymbol\Gamma} = \mathbf{I}_p - \mathcal{P}_{\boldsymbol\Gamma}$ the projection onto its orthogonal complement.

**Notation.** $\lambda_r(\cdot)$ is the $r$-th largest eigenvalue of a symmetric matrix. $\mathbf{B}_\ell$ is the $\ell$-th column of $\mathbf{B}$ and $\|\cdot\|_1$ the $\ell_1$-norm of a vector. $\|\cdot\|_{1,1}$ is the element-wise $\ell_1$-norm of a matrix and $\|\cdot\|_F$ the Frobenius norm. $o(1)$ is a term that tends to zero as $p \to \infty$, and $a \lesssim b$ means $a \le c\,b$ for a constant $c$ that does not depend on $p$.

**Proposition.** Suppose there is a sequence $\tau_p$ bounded away from zero with

$$\lambda_r(\boldsymbol{\Gamma}\boldsymbol{\Sigma}_w\boldsymbol{\Gamma}^\top) \ge \tau_p, \qquad \max_{j}(\boldsymbol{\Gamma}\boldsymbol{\Sigma}_w\boldsymbol{\Gamma}^\top)_{jj} = O(1), \qquad \max_{\ell \le d}\|\mathbf{B}_\ell\|_1 = o(\tau_p),$$

where $\mathbf{B}_\ell$ is the $\ell$-th column of $\mathbf{B}$. Then as $p \to \infty$, $\mathbf{B} = \mathcal{P}^\perp_{\boldsymbol\Gamma}\mathbf{B} + o(1)$ with $\|\mathcal{P}_{\boldsymbol\Gamma}\mathbf{B}\|_F \lesssim \sqrt{p}\,\|\mathbf{B}\|_{1,1}/\tau_p$, and both $\mathcal{P}_{\boldsymbol\Gamma}$ and $\mathbf{B}$ are asymptotically identified from the first two moments of $(\mathbf{x}, \mathbf{y})$.

## Expansion

If $\boldsymbol\Gamma$ were known, projecting $\boldsymbol\theta$ onto the orthogonal complement of its column space removes the confounder exactly: $\mathcal{P}^\perp_{\boldsymbol\Gamma}\boldsymbol\theta = \mathcal{P}^\perp_{\boldsymbol\Gamma}\mathbf{B}\mathbf{x}$. The column space is identified because $\boldsymbol\Gamma\boldsymbol\Sigma_w\boldsymbol\Gamma^\top$ is a rank-$r$ spiked component with eigenvalues at least $\tau_p$, and the sparsity condition makes the unrecoverable part $\mathcal{P}_{\boldsymbol\Gamma}\mathbf{B}$ negligible: a sparse vector has small projection onto a dense, well-spread $r$-dimensional subspace. With $\tau_p = p$ this recovers the Gaussian identification condition of the linear confounder-adjustment literature; here it holds for any exponential family, which covers count data from RNA-seq without a variance-stabilizing transform.

## Sources

- Jin-Hong Du, Larry Wasserman, Kathryn Roeder, "Simultaneous inference for generalized linear models with unmeasured confounders", arXiv:2309.07261 (2023): Section 2.1, Proposition (Identification of $\mathbf{B}$). <https://doi.org/10.48550/arXiv.2309.07261>
