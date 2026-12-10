# Exploding information makes the estimator exact

Along a Wright–Fisher haplotype-frequency path, the observed information about the recombination rate can become infinite in finite time. This page asks what the corrected likelihood estimator of the recombination rate equals when that happens before the end of the observation window.

**Model.** Consider two loci with $K$ alleles at locus A and $L$ alleles at locus B, and let $X(t)=(X_{ij}(t))$ be the haplotype frequencies, a Wright–Fisher diffusion on the simplex $\Delta_{KL-1}=\{x\in[0,1]^{KL}:\sum_{i,j}x_{ij}=1\}$ with diffusion coefficient $V_{(ij),(kl)}(x)=x_{ij}(\delta_{(ij),(kl)}-x_{kl})$ ($\delta$ the Kronecker delta) and drift $c(x)+a(x;\rho)$, where

$$a_{ij}(x;\rho)=\rho\,\big(x_{i\cdot}x_{\cdot j}-x_{ij}\big),\qquad x_{i\cdot}=\sum_l x_{il},\quad x_{\cdot j}=\sum_k x_{kj},$$

is recombination at rate $\rho\ge0$ and $c(x)$ is a known drift (for example, parent-dependent mutation at rates $\theta_A/2$, $\theta_B/2$). The coefficient of linkage disequilibrium of haplotype $(i,j)$ is $D_{ij}=x_{ij}-x_{i\cdot}x_{\cdot j}$. Along the path, $X_{i\cdot}(t)$, $X_{\cdot j}(t)$ and $D_{ij}(t)=X_{ij}(t)-X_{i\cdot}(t)X_{\cdot j}(t)$ are these quantities at $X(t)$. Here $\rho$ is the true recombination rate of the path, and "almost surely" refers to the law of the path under it.

**Information and estimator.** For a path observed on $[0,T]$ and $0\le t\le T$, let $\widetilde X_{ij}(t)=X_{ij}(t)-\int_0^t c_{ij}(X(s))\,ds$ and let the observed information be

$$I_t=\int_0^t\sum_{i,j}\frac{D_{ij}(s)^2}{X_{ij}(s)}\,ds.$$

When $0<I_t<\infty$, let

$$\hat\rho_t=\frac{1}{I_t}\int_0^t\sum_{i,j}\frac{X_{i\cdot}(s)X_{\cdot j}(s)}{X_{ij}(s)}\,d\widetilde X_{ij}(s).$$

This is the maximiser of the log-likelihood of $\rho$ relative to complete linkage ($\rho=0$) from the path on $[0,t]$. Let $S=\inf\{t\ge0:I_t=\infty\}$ and define the corrected estimator

$$\hat\rho_{\mathrm{MLE}}=\mathbf 1_{\{T<S\}}\max\{0,\hat\rho_T\}+\mathbf 1_{\{T\ge S\}}\lim_{t\uparrow S}\hat\rho_t ,$$

where $\mathbf 1_E$ is the indicator of the event $E$.

**Theorem.** If $S\le T$, then $\hat\rho_{\mathrm{MLE}}=\rho$ almost surely: infinite information identifies $\rho$ without error.

## Expansion

Write the path as the solution of $dX=[c(X)+a(X;\rho)]dt+\sigma(X)\,dW$ with $\sigma\sigma^\top=V$. The numerator $N_T$ of the error $\hat\rho_T-\rho$ is then a continuous martingale whose quadratic variation equals $I_T$ (a direct computation using $\sigma\sigma^\top=V$), so the error is $N_T/\langle N\rangle_T$. On $\{\langle N\rangle_T\to\infty\}$ the strong law for martingales gives $N_T/\langle N\rangle_T\to0$, which proves the theorem.

## Depends on

- [Pairwise linkage disequilibria of two multi-allelic loci](../linkage-diseq-2.md)
- [Recombination log-likelihood and its maximiser](recombination-log-likelihood-and-its-maximiser.md)

## Proof depends on

- [Error formula for the recombination estimator](error-formula-for-the-recombination-estimator.md)

## Sources

- Robert C. Griffiths and Paul A. Jenkins, "An estimator for the recombination rate from a continuously observed diffusion of haplotype frequencies", *Journal of Mathematical Biology* 86 (2023), 98, <https://doi.org/10.1007/s00285-023-01931-7>. Numbering as in the preprint arXiv:2212.07747v2, <https://arxiv.org/abs/2212.07747v2>: Section 3.2, Theorem 2.
