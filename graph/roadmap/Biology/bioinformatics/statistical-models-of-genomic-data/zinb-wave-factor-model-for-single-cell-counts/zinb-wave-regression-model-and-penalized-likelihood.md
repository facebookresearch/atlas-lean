# ZINB-WaVE regression model and penalized likelihood

**Distributions.** For $\mu \ge 0$ and $\theta > 0$ the negative binomial probability mass function with mean $\mu$ and inverse dispersion $\theta$ is

$$f_{NB}(y;\mu,\theta) = \frac{\Gamma(y+\theta)}{\Gamma(y+1)\Gamma(\theta)}\Big(\frac{\theta}{\theta+\mu}\Big)^{\theta}\Big(\frac{\mu}{\mu+\theta}\Big)^{y}, \qquad y \in \mathbb{N},$$

with variance $\mu + \mu^2/\theta$; it reduces to the Poisson law as $\theta \to \infty$. For $\pi \in [0,1]$ the zero-inflated negative binomial (ZINB) law is

$$f_{ZINB}(y;\mu,\theta,\pi) = \pi\,\delta_0(y) + (1-\pi) f_{NB}(y;\mu,\theta),$$

where $\pi$ is the probability that a zero (a dropout) is observed in place of the actual count.

**Model.** Let $Y_{ij}$ be the count of gene $j \in \{1,\dots,J\}$ in cell $i \in \{1,\dots,n\}$, where $n \ge 1$ and $J \ge 2$, modelled as independent ZINB variables with parameters $\mu_{ij}, \theta_{ij}, \pi_{ij}$ satisfying

$$\ln \mu = X\beta_\mu + (V\gamma_\mu)^\top + W\alpha_\mu + O_\mu, \qquad \operatorname{logit}\pi = X\beta_\pi + (V\gamma_\pi)^\top + W\alpha_\pi + O_\pi, \qquad \ln\theta_{ij} = \zeta_j .$$

Here $X$ is a known $n \times M$ matrix of cell-level covariates with $M \times J$ coefficient matrices $\beta = (\beta_\mu,\beta_\pi)$; $V$ is a known $J \times L$ matrix of gene-level covariates with $L \times n$ coefficient matrices $\gamma = (\gamma_\mu,\gamma_\pi)$; $W$ is an unobserved $n \times K$ matrix of latent cell-level factors with $K \times J$ loadings $\alpha = (\alpha_\mu,\alpha_\pi)$; $O_\mu, O_\pi$ are known offsets; and $\zeta \in \mathbb{R}^J$ are gene-wise log inverse dispersions. A column of ones in $X$ gives gene-specific intercepts (baseline expression), and a column of ones in $V$ gives cell-specific intercepts; the decomposition $1_n\beta_1 + (1_J\gamma_1)^\top$ is unique only up to an additive constant.

**Estimator.** With log-likelihood $\ell(\beta,\gamma,W,\alpha,\zeta) = \sum_{i,j}\ln f_{ZINB}(Y_{ij};\mu_{ij},\theta_{ij},\pi_{ij})$, the parameters are estimated by maximizing $\ell - \mathrm{Pen}$ with

$$\mathrm{Pen} = \frac{\epsilon_\beta}{2}\|\beta^0\|^2 + \frac{\epsilon_\gamma}{2}\|\gamma^0\|^2 + \frac{\epsilon_W}{2}\|W\|^2 + \frac{\epsilon_\alpha}{2}\|\alpha\|^2 + \frac{\epsilon_\zeta}{2}\operatorname{Var}(\zeta),$$

where $\|\cdot\|$ is the Frobenius norm, $\beta^0,\gamma^0$ exclude the unpenalized intercept rows, and $\operatorname{Var}(\zeta)$ is the sample variance of the entries of $\zeta$. The balanced default is $\epsilon_\beta = \epsilon_\alpha = \epsilon/J$, $\epsilon_\gamma = \epsilon_W = \epsilon/n$, $\epsilon_\zeta = \epsilon$. For some design with $n = 1$, $J = 2$, $M = L = K = 1$, some count array and some $\epsilon > 0$, the penalized likelihood with the balanced weights is not concave; the estimates are the local maxima of $\ell - \mathrm{Pen}$ at which the columns of $W$ and of $\alpha^\top = (\alpha_\mu, \alpha_\pi)^\top$ are orthogonal. For $\epsilon_W, \epsilon_\alpha > 0$ there is a singular value decomposition $W(\alpha_\mu, \alpha_\pi) = U\operatorname{diag}(s)V^\top$ with $s_1 \ge \dots \ge s_K \ge 0$ and $U^\top U = V^\top V$ the diagonal matrix with entry $1$ where $s_k > 0$ and $0$ elsewhere such that replacing $W$ by $(\epsilon_\alpha/\epsilon_W)^{1/4}U\operatorname{diag}(s)^{1/2}$ and $(\alpha_\mu, \alpha_\pi)$ by $(\epsilon_W/\epsilon_\alpha)^{1/4}\operatorname{diag}(s)^{1/2}V^\top$, the other parameters unchanged, keeps both products $W\alpha_\mu$ and $W\alpha_\pi$, the law of $Y$ and $\ell$, makes the columns of $W$ and of $\alpha^\top$ orthogonal, gives the least value of $\epsilon_W\|W\|^2 + \epsilon_\alpha(\|\alpha_\mu\|^2 + \|\alpha_\pi\|^2)$ among all factorizations with the same two products, and so does not increase $\mathrm{Pen}$ or decrease $\ell - \mathrm{Pen}$.

## Remarks

The source's claims beyond the statement above. Risso et al. (2018), Methods, "ZINB-WaVE model": "V can also include a constant column of ones, $\mathbf{1}_J$, to account for cell-specific intercepts, such as size factors representing differences in library sizes." (italics not reproduced) Methods, "ZINB-WaVE estimation procedure": "The penalty tends to shrink the estimated parameters to 0, except for the cell and gene-specific intercepts which are not penalized and the dispersion parameters which are not shrunk towards 0 but instead towards a constant value across genes." and "the likelihood only depends on W and α through their product R = Wα" (italics not reproduced).

## Sources

- D. Risso, F. Perraudeau, S. Gribkova, S. Dudoit, J.-P. Vert, "A general and flexible method for signal extraction from single-cell RNA-seq data", Nature Communications 9 (2018) 284, Methods ("ZINB-WaVE model", Eqs. (1)–(5), and "ZINB-WaVE estimation procedure"), <https://doi.org/10.1038/s41467-017-02554-5>, PMCID PMC5773593.
