# Closed-form variational updates for CAFEH

This page is about how the posterior of the CAFEH model over its latent variables is approximated in practice. It names the variational family that is used and the form of the updates of the fitting algorithm.

Let $Y \in \mathbb{R}^{N \times T}$ hold $T$ traits for $N$ individuals and $X \in \mathbb{R}^{N \times G}$ their genotypes at $G$ variants in a locus. The CAFEH model is $Y_{it} = X_i^\top b_t + \epsilon_{it}$, $\epsilon_{it} \sim \mathcal{N}(0, \tau_t^{-1})$ i.i.d., with $b_t = \sum_{k=1}^{K} \varphi_k\, s_{tk}\, w_{tk}$, $\varphi_k \sim \mathrm{Categorical}(\pi_0)$, $s_{tk} \sim \mathrm{Bernoulli}(p_{0k})$, $w_{tk} \sim \mathcal{N}(0, \alpha_{tk}^{-1})$, $\alpha_{tk} \sim \mathrm{Gamma}(a_0, b_0)$ and $\tau_t \sim \mathrm{Gamma}(c_0, d_0)$. Here $X_i$ is the $i$-th row of $X$, $b_t \in \mathbb{R}^G$ is the effect vector of trait $t$, $K$ is the number of components, $\varphi_k \in \{0,1\}^G$ is a one-hot vector selecting the causal variant of component $k$ (shared by all traits), $\pi_0$ is the prior over variants, $s_{tk}$ switches component $k$ on or off in trait $t$, $w_{tk}$ is the effect of component $k$ in trait $t$, $p_{0k}$ is the prior probability that component $k$ is active in each trait, $\alpha_{tk}$ is the prior precision of $w_{tk}$, $\tau_t$ is the residual precision of trait $t$, and $a_0, b_0, c_0, d_0$ are fixed hyperparameters. Each $q(\cdot)$ below is a variational distribution over the latent variable it names, and coordinate ascent updates one factor at a time while the other factors stay fixed.

**Proposition.** The posterior is approximated by coordinate-ascent variational inference over the factorized family $\prod_{t,k} q(w_{tk} \mid \varphi_k, s_{tk})\, q(s_{tk})\, q(\alpha_{tk}) \prod_k q(\varphi_k) \prod_t q(\tau_t)$, all of whose updates are in closed form.

## Depends on

- [CAFEH model and component colocalization](cafeh-model-and-component-colocalization.md)

## Proof depends on

None.

## Sources

- M. Arvanitis, K. Tayeb, B. J. Strober and A. Battle, "Redefining tissue specificity of genetic regulation of gene expression in the presence of allelic heterogeneity", The American Journal of Human Genetics 109 (2022), 223–239, Material and methods, section "Variational inference for CAFEH", <https://doi.org/10.1016/j.ajhg.2022.01.002> (PMC8874223).
