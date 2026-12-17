# Sample complexity of species-tree inference under duplication, loss, and coalescence

Hill, Legried and Roch bound the number of gene trees with which ASTRAL-one recovers the species tree under the duplication–loss–coalescence (DLCoal) model, and ask whether a matching lower bound holds, whether their dependence on the duplication and loss parameters is optimal, and whether other ways of processing gene trees reduce it.

**Model.** In the DLCoal model on a rooted binary species tree with $n$ leaves, minimum branch length $f$ (coalescent units) and depth $\Delta$, a locus tree grows from one gene copy at the root by duplication at rate $\lambda$ and loss at rate $\mu$, $\lambda\ne\mu$, and gene trees arise from the coalescent inside the locus tree. Gene trees are multi-labeled: a species may carry several copies. Let $\sigma$ be the minimum, over species quartets, of the probability that each species of the quartet has at least one copy, and $\alpha$ the maximum expected number of gene lineages at a vertex of the species tree. The regime $\mu>\lambda$ is subcritical and $\lambda>\mu$ supercritical.

**Known bound.** The sample-complexity bound for [ASTRAL-one under the DLCoal model](../inference-and-comparison/identifiability-of-phylogenetic-tree-mixtures/tree-space-consensus-and-identifiability/sample-complexity-of-tree-and-ancestral-reconstruction/sample-complexity-of-quartet-methods-under-dlcoal/sample-complexity-of-astral-one-under-the-dlcoal-model.md) grows polynomially in $\alpha$ and $1/\sigma$.

**Questions.** (a) Is there a lower bound, and a matching upper bound, on the number of gene trees required by ASTRAL-one and similar methods, including ASTRAL-multi? In particular, is the dependence on $\alpha$ (supercritical regime) and on $\sigma$ (subcritical regime) optimal? (b) Are there ways of processing multi-labeled gene trees, not necessarily quartet-based, that dampen or exclude the effect of $\alpha$?

## What would settle it

For (a): a lower bound on the number of gene trees needed by ASTRAL-one (or a stated class of quartet-based methods) matching the known upper bound up to constants, including the exact dependence on $\alpha$ and $\sigma$. For (b): an estimator whose sample complexity is bounded independently of $\alpha$ (or with a weaker dependence), with proof, or a lower bound showing that every estimator suffers the same dependence.

## Status

Status (as of 2026-12-12): Open problem as posed by Hill, Legried and Roch (2022, Section 2 and Section 5 "Concluding remarks" of arXiv:2007.06697v1). This page records the cited open problem and asserts no theorem or independent status certification beyond the cited sources.

The source writes: "can we derive a lower bound (and matching upper bound) on the required number of gene trees for ASTRAL-one and similar methods (including ASTRAL-multi)? In particular, is our dependence on $\alpha$ (in the supercritical regime) and $\sigma$ (in the subcritical regime) optimal?" and "are there alternative ways of processing multi-labeled gene trees (not necessarily quartet-based) that dampen or even exclude the effect of $\alpha$?"; Section 2 states that "it is an open problem whether other inference methods (perhaps not based on quartets) are less sensitive" to the large numbers of copies. The DLCoal model is due to Rasmussen and Kellis, and statistical consistency of quartet methods under it is [the theorem of Markin and Eulenstein](../inference-and-comparison/constrained-tree-merging-and-skyline-models/phylogenetic-dating-and-birth-death-diversification/gene-trees-species-trees-and-reconciliation/quartet-species-trees-from-multicopy-gene-trees/consistency-of-quartet-inference-under-the-duplication-loss-coalescent.md).

## Depends on

- [Sample complexity of ASTRAL-one under the DLCoal model](../inference-and-comparison/identifiability-of-phylogenetic-tree-mixtures/tree-space-consensus-and-identifiability/sample-complexity-of-tree-and-ancestral-reconstruction/sample-complexity-of-quartet-methods-under-dlcoal/sample-complexity-of-astral-one-under-the-dlcoal-model.md)

## Proof depends on

None.

## Expansion

This node still needs breaking down before it is a single statement task: the source asks for lower and matching upper bounds and for alternative methods, which become propositions only once candidate bound functions are fixed. Planned pages: (1) the DLCoal model on rooted binary species trees, multi-labeled gene trees and the quantities $\sigma$ and $\alpha$; (2) ASTRAL-one and ASTRAL-multi and the number of gene trees needed for recovery with probability at least $1-\varepsilon$; (3) for a candidate bound function, the proposition that ASTRAL-one needs at least that many gene trees, so that the known upper bound is tight; (4) for a candidate estimator, the proposition that its sample complexity depends on $\alpha$ more weakly than the known ASTRAL-one bound.

## Sources

- M. Hill, B. Legried, S. Roch, "Species tree estimation under joint modeling of coalescence and duplication: sample complexity of quartet methods", *The Annals of Applied Probability* 32(6) (2022), 4681–4705. <https://doi.org/10.1214/22-AAP1799>; Sections 2 and 5 of arXiv:2007.06697v1. <https://arxiv.org/abs/2007.06697v1>
- M. D. Rasmussen, M. Kellis, "Unified modeling of gene duplication, loss, and coalescence using a locus tree", *Genome Research* 22(4) (2012), 755–765. <https://doi.org/10.1101/gr.123901.111>
- A. Markin, O. Eulenstein, "Quartet-based inference is statistically consistent under the unified duplication-loss-coalescence model", *Bioinformatics* 37(22) (2021), 4064–4074. <https://doi.org/10.1093/bioinformatics/btab414>
