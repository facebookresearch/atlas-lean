# CAFEH model and component colocalization

This page sets out CAFEH, a Bayesian model of many traits measured on the same individuals at one genomic locus that may hold several causal variants. It also says how fine-mapping and colocalization between traits are read from the latent variables of the model.

Let $Y \in \mathbb{R}^{N \times T}$ hold $T$ traits (e.g. expression of one gene in $T$ tissues) for $N$ individuals and $X \in \mathbb{R}^{N \times G}$ their genotypes at $G$ variants in a locus. Write $Y_{it}$ for trait $t$ of individual $i$, $X_i \in \mathbb{R}^G$ for the genotypes of individual $i$ (the $i$-th row of $X$), and $b_t \in \mathbb{R}^G$ for the vector of effects of the $G$ variants on trait $t$.

**Definition.** **CAFEH** (colocalization and fine-mapping in the presence of allelic heterogeneity) assumes the additive models $Y_{it} = X_i^\top b_t + \epsilon_{it}$, $\epsilon_{it} \sim \mathcal{N}(0, \tau_t^{-1})$ i.i.d., with effects built from $K$ shared single-variant components:
$$b_t = \sum_{k=1}^{K} \varphi_k\, s_{tk}\, w_{tk}, \qquad \varphi_k \sim \mathrm{Categorical}(\pi_0), \quad s_{tk} \sim \mathrm{Bernoulli}(p_{0k}), \quad w_{tk} \sim \mathcal{N}(0, \alpha_{tk}^{-1}),$$
with $\alpha_{tk} \sim \mathrm{Gamma}(a_0, b_0)$ and $\tau_t \sim \mathrm{Gamma}(c_0, d_0)$. Here $\varphi_k \in \{0,1\}^G$ is a one-hot vector selecting the causal variant of component $k$ (shared by all traits), $\pi_0$ is the prior over variants, and $s_{tk}$ switches component $k$ on or off in trait $t$, with a trait- and component-specific effect $w_{tk}$. Further, $\tau_t$ is the residual precision of trait $t$, $p_{0k}$ is the prior probability that component $k$ is active in each trait, $\alpha_{tk}$ is the prior precision of the effect $w_{tk}$, and $a_0, b_0, c_0, d_0$ are fixed Gamma hyperparameters. **Fine-mapping** is inference on $\varphi_1, \dots, \varphi_K$: the posterior of $\varphi_k$ concentrates on a group of linked variants carrying one association signal. **Colocalization** is read off the activity indicators: traits $t_1, t_2$ **colocalize in component $k$** if $s_{t_1 k} = s_{t_2 k} = 1$; they colocalize in some component if this holds for at least one $k$. At most $K$ variants have nonzero effect in each trait. For $T = 1$ the model is the Sum of Single Effects (SuSiE) model with a spike-and-slab prior on each single effect.

## Depends on

- [The five colocalization hypotheses](coloc-hypothesis.md)

## Proof depends on

None.

## Expansion

Pairwise colocalization methods such as coloc enumerate configurations under at most one causal variant per trait, so loci with several distinct causal variants in high LD can be mislabelled as shared, or as distinct, depending on which variant leads in each trait. Meta-analysis-based sharing calls (e.g. Metasoft) inflate sharing further, because they compare effect estimates at one variant regardless of whether the same causal signal drives them. CAFEH separates the question "which variants are causal" (shared $\varphi_k$) from "which traits each causal variant acts on" (per-trait $s_{tk}$), so allelic heterogeneity is a set of components, each colocalizing in its own subset of traits. Giving every effect its own precision $\alpha_{tk}$ lets effect magnitudes vary freely across traits and components. Pooling traits sharpens the posterior on $\varphi_k$, which improves fine-mapping power for shared variants.

## Sources

- M. Arvanitis, K. Tayeb, B. J. Strober and A. Battle, "Redefining tissue specificity of genetic regulation of gene expression in the presence of allelic heterogeneity", The American Journal of Human Genetics 109 (2022), 223–239, Material and methods, section "CAFEH", <https://doi.org/10.1016/j.ajhg.2022.01.002> (PMC8874223).
