# Independent-sites likelihood selects the majority site pattern

**Setting.** Three species `$A, B, C$` with one sequence each evolve under the multispecies coalescent with a molecular clock and the Jukes–Cantor substitution model. The three possible rooted species trees are `$S_1 = ((A,B),C)$`, `$S_2 = ((B,C),A)$` and `$S_3 = ((C,A),B)$`. Parameters are finite divergence times `$0 < \tau_1 < \tau_0$` and positive finite ancestral population size parameters `$\theta_0,\theta_1$`, measured in expected substitutions per site, with `$\theta=4N\mu$` and substitution rate normalized to `$\mu=1$`. At each of `$m$` loci of `$n$` sites, the data are the counts `$x_{ij}$` of the five site patterns `$j = 0, \dots, 4$`: `$xxx$`, `$xxy$`, `$yxx$`, `$xyx$`, `$xyz$` (for distinct nucleotides `$x, y, z$`; pattern `$xxy$` means `$A$` and `$B$` agree). Each locus satisfies `$\sum_j x_{ij}=n$`. Let `$x_{\cdot j} = \sum_i x_{ij}$` be the counts pooled across loci. The _independent-sites maximum likelihood_ method (isml, coalescent-aware concatenation) treats every site as an independent draw from the marginal site-pattern distribution `$\bar p_j(S, \theta)$`, obtained by averaging the pattern probabilities over the coalescent distribution of gene trees and times, and maximizes `$\prod_j \bar p_j(S, \theta)^{x_{\cdot j}}$` over `$S$` and parameters `$\theta$`. Inference statements below concern attained maxima in this nondegenerate parameter domain; existence of a maximum is not asserted. Concatenation maximizes the single-gene-tree Jukes–Cantor likelihood over the three rooted clock topologies and finite node ages `$0<t_1<t_0$`.

**Theorem.**

1. If the true species tree is `$S_1$` with parameters `$\theta_1$`, then `$\bar p_1 > \bar p_2 = \bar p_3$`, with the corresponding inequalities and equalities for `$S_2,S_3$`.
2. Every attained isml maximum has topology `$S_1$` if `$x_{\cdot 1} > \max\{x_{\cdot 2}, x_{\cdot 3}\}$`, and symmetrically for `$S_2, S_3$`. At every common parameter value, the majority topology has strictly greater isml likelihood than either other topology. At every common pair of clock ages, it likewise has strictly greater concatenation likelihood.

Hence every attained isml maximum chooses the same species tree as every attained maximum-likelihood concatenation estimate whenever one pooled count among `$x_{\cdot 1}, x_{\cdot 2}, x_{\cdot 3}$` is strictly largest, since every attained concatenation maximum also selects `$G_1$` if `$x_{\cdot 1} > \max(x_{\cdot 2}, x_{\cdot 3})$`. Both agree with the parameter-free rule selecting the largest cherry-pattern count, resolving ties in the order `$S_1,S_2,S_3$`. For a fixed positive locus length `$n$`, assume measurable independent loci, each having the MSC–JC joint law obtained by drawing one gene tree and its times and then drawing its sites conditionally independently on that shared genealogy. As `$m\to\infty$`, the probability that this count rule and all attained likelihood estimates select the true species tree tends to one, without needing parameter estimates.

## Expansion

(1) The marginal probabilities average over four gene-tree classes: the gene tree $((A,B),C)$ formed after the $AB$ speciation, and three equiprobable topologies formed in the ancestral population. The three ancestral topologies contribute equally to $xxy$, $yxx$ and $xyx$, while the first one strictly favours $xxy$. (2) If $x_{\cdot 1} > x_{\cdot 2}$, swapping the roles of patterns $1$ and $2$ maps the maximized likelihood under $S_2$ to a likelihood under $S_1$ that is at least as large, because $q_1^{x_{\cdot1}} q_2^{x_{\cdot2}} > q_1^{x_{\cdot2}} q_2^{x_{\cdot1}}$ whenever $q_1 > q_2 > 0$.

Statement prerequisites:

- [Jukes–Cantor transition probability](../../../phylogenetics/substitution-models/jukes-cantor-model/jc-prob.md)
- [The multispecies coalescent](../gene-tree-prob.md)
- [Rooted binary species tree with branch lengths](../species-tree.md)

Proof prerequisites:

Its proof consists of the steps listed under Expansion.

## Sources

- T. Zhu and Z. Yang, "Complexity of the simplest species tree problem", *Molecular Biology and Evolution* (2021), Theorem 3 and the sections on concatenation and isml. <https://doi.org/10.1093/molbev/msab009> (PMC8382899) The source does not prove the strict concatenation-likelihood inequality at every common pair of clock ages (item 2, last sentence), nor the convergence for the count rule and the concatenation estimates (last sentence above the Expansion); it states the consistency of the isml species-tree estimate (Table 3, note).
