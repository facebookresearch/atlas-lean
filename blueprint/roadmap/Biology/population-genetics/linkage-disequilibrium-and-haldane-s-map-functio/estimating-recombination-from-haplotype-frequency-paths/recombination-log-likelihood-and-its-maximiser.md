# Recombination log-likelihood and its maximiser

Suppose the whole path of two-locus haplotype frequencies under a Wright–Fisher diffusion with recombination is observed over a time interval. What is the likelihood of the recombination rate, and which value of the rate maximises it? This page gives the likelihood relative to complete linkage and its maximiser.

**Model.** Consider two loci with $K$ alleles at locus A and $L$ alleles at locus B, and let $X(t)=(X_{ij}(t))$ be the haplotype frequencies, a Wright–Fisher diffusion on the simplex $\Delta_{KL-1}=\{x\in[0,1]^{KL}:\sum_{i,j}x_{ij}=1\}$ with diffusion coefficient $V_{(ij),(kl)}(x)=x_{ij}(\delta_{(ij),(kl)}-x_{kl})$ ($\delta$ the Kronecker delta) and drift $c(x)+a(x;\rho)$, where

$$a_{ij}(x;\rho)=\rho\,\big(x_{i\cdot}x_{\cdot j}-x_{ij}\big),\qquad x_{i\cdot}=\sum_l x_{il},\quad x_{\cdot j}=\sum_k x_{kj},$$

is recombination at rate $\rho\ge0$ and $c(x)$ is a known drift (for example, parent-dependent mutation at rates $\theta_A/2$, $\theta_B/2$). The coefficient of linkage disequilibrium of haplotype $(i,j)$ is $D_{ij}=x_{ij}-x_{i\cdot}x_{\cdot j}$. Along the path, $X_{i\cdot}(t)$, $X_{\cdot j}(t)$ and $D_{ij}(t)=X_{ij}(t)-X_{i\cdot}(t)X_{\cdot j}(t)$ are these quantities at $X(t)$, and $D(t)=(D_{ij}(t))$.

**Likelihood.** For a path observed on $[0,T]$, let $\widetilde X_{ij}(t)=X_{ij}(t)-\int_0^t c_{ij}(X(s))\,ds$ and let the observed information be

$$I_T=\int_0^T\sum_{i,j}\frac{D_{ij}(t)^2}{X_{ij}(t)}\,dt.$$

The likelihood $L_T(\rho)$ is the Radon–Nikodym derivative of the law of the path on $[0,T]$ under recombination rate $\rho$ with respect to its law under $\rho=0$ (complete linkage) with the same drift $c$.

**Theorem.** Assume the source's standing condition that, for every value of $\rho$, $I_T<\infty$ with probability 1 under the law of the path with recombination rate $\rho$. Then the likelihood is this Radon–Nikodym derivative, and the log-likelihood relative to complete linkage ($\rho=0$) is the quadratic

$$\log L_T(\rho)=\rho\int_0^T\sum_{i,j}\frac{X_{i\cdot}X_{\cdot j}}{X_{ij}}\,d\widetilde X_{ij}-\frac{\rho^2}{2}\,I_T.$$

If moreover $I_T>0$ (that is, $D(t)\ne0$ on a set of times of positive measure, so the path is not in linkage equilibrium almost all the time), the quadratic has negative leading coefficient and its unique maximiser over all real $\rho$ is

$$\hat\rho_T=\frac{1}{I_T}\int_0^T\sum_{i,j}\frac{X_{i\cdot}(t)X_{\cdot j}(t)}{X_{ij}(t)}\,d\widetilde X_{ij}(t),$$

which need not be nonnegative.

## Expansion

The likelihood comes from Girsanov's theorem applied to the first $KL-1$ coordinates, whose covariance matrix $V^*$ is invertible with an explicit inverse. The singular last coordinate drops out because $\sum_{ij}d\widetilde X_{ij}=0$. Since the drift is linear in $\rho$, the log-likelihood is quadratic with leading coefficient $-I_T/2$, which is negative when $0<I_T<\infty$. When the standing condition fails but the observed path has $I_T<\infty$, the source reads the same expression as a quasi-log-likelihood. The rectification $\max\{0,\cdot\}$ handles paths that point to negative $\rho$.

## Depends on

- [Pairwise linkage disequilibria of two multi-allelic loci](../linkage-diseq-2.md)

## Proof depends on

None.

## Sources

- Robert C. Griffiths and Paul A. Jenkins, "An estimator for the recombination rate from a continuously observed diffusion of haplotype frequencies", *Journal of Mathematical Biology* 86 (2023), 98, <https://doi.org/10.1007/s00285-023-01931-7>. Numbering as in the preprint arXiv:2212.07747v2, <https://arxiv.org/abs/2212.07747v2>: Section 2.2, Theorem 1; Section 3.2.
