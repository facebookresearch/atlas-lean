# Limit information of deterministic recombination

Consider a path of the deterministic two-locus recombination model, with no mutation and no genetic drift. How much observed information about the recombination rate accumulates along it as the observation time grows? This page describes the long-time behaviour of that information.

**Model.** Consider two loci with $K$ alleles at locus A and $L$ alleles at locus B, with haplotype frequencies $X(t)=(X_{ij}(t))$ in the simplex $\Delta_{KL-1}=\{x\in[0,1]^{KL}:\sum_{i,j}x_{ij}=1\}$. In the Wright–Fisher diffusion of these frequencies the drift is $c(x)+a(x;\rho)$, where

$$a_{ij}(x;\rho)=\rho\,\big(x_{i\cdot}x_{\cdot j}-x_{ij}\big),\qquad x_{i\cdot}=\sum_l x_{il},\quad x_{\cdot j}=\sum_k x_{kj},$$

is recombination at rate $\rho\ge0$ and $c(x)$ is a known drift, here mutation at rates $\theta_A/2$ and $\theta_B/2$ at loci A and B. The deterministic recombination model takes $\theta_A=\theta_B=0$ (so $c=0$) and no noise. Its path solves $\frac{dX_{ij}}{dt}=\rho\,\big(X_{i\cdot}X_{\cdot j}-X_{ij}\big)$ for all $i,j$, from an initial point $x(0)=(x_{ij}(0))$ with marginals $x_{i\cdot}(0)=\sum_l x_{il}(0)$ and $x_{\cdot j}(0)=\sum_k x_{kj}(0)$. The initial point is interior when every $x_{ij}(0)>0$. The coefficient of linkage disequilibrium of haplotype $(i,j)$ is $D_{ij}(t)=X_{ij}(t)-X_{i\cdot}(t)X_{\cdot j}(t)$, and $D(t)=(D_{ij}(t))$.

**Information.** The observed information on $[0,T]$ is

$$I_T=\int_0^T\sum_{i,j}\frac{D_{ij}(t)^2}{X_{ij}(t)}\,dt.$$

**Theorem.** In the deterministic recombination model ($\theta_A=\theta_B=0$, no noise) with $\rho>0$ and an interior initial point with some $D_{ij}(0)\ne0$, $I_T$ increases to the finite limit $\rho^{-1}\sum_{i,j}x_{i\cdot}(0)x_{\cdot j}(0)\log\big(x_{i\cdot}(0)x_{\cdot j}(0)/x_{ij}(0)\big)$ as $T\to\infty$.

The hypothesis $\rho>0$ is needed: for $\rho=0$ the deterministic path is constant, so $I_T$ grows linearly in $T$ whenever $D(0)\ne0$.

## Depends on

- [Pairwise linkage disequilibria of two multi-allelic loci](../linkage-diseq-2.md)
- [Recombination log-likelihood and its maximiser](recombination-log-likelihood-and-its-maximiser.md)

## Proof depends on

None.

## Sources

- Robert C. Griffiths and Paul A. Jenkins, "An estimator for the recombination rate from a continuously observed diffusion of haplotype frequencies", *Journal of Mathematical Biology* 86 (2023), 98, <https://doi.org/10.1007/s00285-023-01931-7>. Numbering as in the preprint arXiv:2212.07747v2, <https://arxiv.org/abs/2212.07747v2>: Section 3.2.1 (Deterministic model).
