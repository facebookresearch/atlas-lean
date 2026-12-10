# Error formula for the recombination estimator

Treat the observed two-locus haplotype-frequency path as the solution of a stochastic differential equation. How far is the likelihood estimate of the recombination rate from the true rate? This page writes the estimation error as a stochastic integral against the driving Brownian motion.

**Model.** Consider two loci with $K$ alleles at locus A and $L$ alleles at locus B, and let $X(t)=(X_{ij}(t))$ be the haplotype frequencies, a Wright–Fisher diffusion on the simplex $\Delta_{KL-1}=\{x\in[0,1]^{KL}:\sum_{i,j}x_{ij}=1\}$ with diffusion coefficient $V_{(ij),(kl)}(x)=x_{ij}(\delta_{(ij),(kl)}-x_{kl})$ ($\delta$ the Kronecker delta) and drift $c(x)+a(x;\rho)$, where

$$a_{ij}(x;\rho)=\rho\,\big(x_{i\cdot}x_{\cdot j}-x_{ij}\big),\qquad x_{i\cdot}=\sum_l x_{il},\quad x_{\cdot j}=\sum_k x_{kj},$$

is recombination at rate $\rho\ge0$ and $c(x)$ is a known drift (for example, parent-dependent mutation at rates $\theta_A/2$, $\theta_B/2$). The coefficient of linkage disequilibrium of haplotype $(i,j)$ is $D_{ij}=x_{ij}-x_{i\cdot}x_{\cdot j}$. Along the path, $X_{i\cdot}(t)$, $X_{\cdot j}(t)$ and $D_{ij}(t)=X_{ij}(t)-X_{i\cdot}(t)X_{\cdot j}(t)$ are these quantities at $X(t)$. Here $\rho$ is the true recombination rate of the path, $W=(W_k)$ is a $(KL-1)$-dimensional standard Brownian motion, and $\sigma(x)=(\sigma_{(ij),k}(x))$ is a $KL\times(KL-1)$ matrix.

**Information and estimator.** For $t\ge0$, let $\widetilde X_{ij}(t)=X_{ij}(t)-\int_0^t c_{ij}(X(s))\,ds$ and let the observed information be $I_t=\int_0^t\sum_{i,j}D_{ij}(s)^2/X_{ij}(s)\,ds$. Let $S=\inf\{t\ge0:I_t=\infty\}$. When $0<I_T<\infty$, the maximum likelihood estimate of $\rho$ from the path on $[0,T]$, before the rectification to $[0,\infty)$, is

$$\hat\rho_T=\frac{1}{I_T}\int_0^T\sum_{i,j}\frac{X_{i\cdot}(t)X_{\cdot j}(t)}{X_{ij}(t)}\,d\widetilde X_{ij}(t).$$

**Proposition.** On $\{T<S\}\cap\{I_T>0\}$, writing the path as the solution of $dX=[c(X)+a(X;\rho)]dt+\sigma(X)\,dW$ with $\sigma\sigma^\top=V$,

$$\hat\rho_T-\rho=-\frac{1}{I_T}\int_0^T\sum_{i,j}\frac{D_{ij}(t)}{X_{ij}(t)}\sum_{k}\sigma_{(ij),k}(X(t))\,dW_k(t).$$

## Expansion

Substituting the SDE into $\hat\rho_T$ gives the error formula.

## Depends on

- [Pairwise linkage disequilibria of two multi-allelic loci](../linkage-diseq-2.md)
- [Recombination log-likelihood and its maximiser](recombination-log-likelihood-and-its-maximiser.md)

## Proof depends on

None.

## Sources

- Robert C. Griffiths and Paul A. Jenkins, "An estimator for the recombination rate from a continuously observed diffusion of haplotype frequencies", *Journal of Mathematical Biology* 86 (2023), 98, <https://doi.org/10.1007/s00285-023-01931-7>. Numbering as in the preprint arXiv:2212.07747v2, <https://arxiv.org/abs/2212.07747v2>: Section 3.2, Proposition 1.
