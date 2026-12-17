# Reconstruction threshold for general time-reversible models on trees

For a reversible rate matrix $Q$, Mossel, Roch and Sly ask whether there exists a unique critical edge length $g_{\mathrm{ML}}(Q)$ such that ancestral state reconstruction on rooted binary trees holds below it and fails above it, and, if it exists, what its value is.

**Model.** Fix $q\ge 2$ and a general time-reversible (GTR) rate matrix $Q$: a $q\times q$ matrix with nonnegative off-diagonal entries and zero row sums, reversible with respect to a positive probability vector $\pi$ ($\pi_iQ_{ij}=\pi_jQ_{ji}$), and irreducible. Following the source's Definition 1, a phylogeny is a rooted tree with positive edge weights $\tau(e)$ in which every internal vertex has degree $3$ except the root, which has degree $2$. A state drawn from $\pi$ at the root is propagated along each edge $e$ by the transition matrix $e^{\tau(e)Q}$, independently over edges.

**Ancestral state reconstruction (ASR).** In the source's words, ASR asks: "Given a fully specified rooted tree and a single state at each leaf of the tree, estimate (better than 'random') the state at the root of the tree, independently of the depth of the tree." In the source's Section 4 the question is posed on homogeneous trees: the complete binary tree with $\ell$ levels and every edge length equal to $\tau>0$, with $\mu^{\ell,i}_Q$ the leaf distribution given root state $i$; ASR at edge length $\tau$ is solvable when the root state can be estimated better than random uniformly in $\ell$. Linear estimators succeed exactly below $g_{\mathrm{Lin}}(Q)=\lambda_Q^{-1}\ln\sqrt2$, where $-\lambda_Q$ is the largest negative eigenvalue of $Q$ (the Kesten–Stigum bound for binary branching).

**Question.** For a general reversible $Q$, is there a unique threshold $g_{\mathrm{ML}}(Q)$ such that ASR on homogeneous binary trees is solvable for $\tau<g_{\mathrm{ML}}(Q)$ and not solvable for $\tau>g_{\mathrm{ML}}(Q)$, and what is its value? The symmetric case, including the 4-state Jukes–Cantor model, is recorded on [the page on reconstruction thresholds for $q$-state Potts models](potts-phylogenetic-reconstruction-threshold.md).

## What would settle it

For each reversible $Q$ (or an explicit class of rate matrices), a proof that the set of edge lengths $\tau$ at which ASR is solvable is an interval $(0,g_{\mathrm{ML}}(Q))$, together with the value of $g_{\mathrm{ML}}(Q)$; or a reversible $Q$ for which the solvable edge lengths do not form such an interval.

## Status

Status (as of 2026-12-12): Open problem as posed by Mossel, Roch and Sly (2011, Section 1, paragraph "Reconstruction thresholds", and Section 4 after Theorem 3). This page records the cited open problem and asserts no theorem or independent status certification beyond the cited sources.

Section 1 of the source states: "For general reversible rate matrices, it is not even known whether there is a unique reconstruction threshold $g_{\mathrm{ML}}(Q)$ such that ASR is possible for $\tau^+(T)<g_{\mathrm{ML}}(Q)$ and impossible for $\tau^+(T)>g_{\mathrm{ML}}(Q)$. The general question of finding the threshold $g_{\mathrm{ML}}(Q)$ for ASR is extremely challenging and has been answered for only a very small number of channels." Section 4 repeats the question for homogeneous trees with fixed edge length $\tau$ and adds: "The existence of the threshold $g_{\mathrm{ML}}(Q)$ has been established for a few models, e.g. for so-called random cluster models, which include the binary asymmetric channel and the Potts model [Mos01]." The source also records $g_{\mathrm{ML}}(Q)\ge g_{\mathrm{Lin}}(Q)$, with equality for the two-state symmetric (CFN) model and strict inequality for symmetric models on $q\ge 5$ states. Mossel and Peres establish the linear-estimator threshold.

## Depends on

None.

## Proof depends on

None.

## Expansion

This node still needs breaking down before it is a single statement task: the source's question has two parts (existence of a unique threshold, then its value) and leaves ASR solvability informal, so the expansion must first fix definitions and then split the question into yes/no propositions. Planned pages: (1) GTR rate matrices and the broadcast of a $\pi$-distributed root state on homogeneous binary trees with edge length $\tau$; (2) ASR solvability at $\tau$, formalized from the source's informal definition through the leaf distributions $\mu^{\ell,i}_Q$; (3) the proposition that, for every irreducible reversible $Q$, the set of solvable $\tau$ is an interval $(0,g)$; (4) for each class of $Q$ for which an explicit value is proposed, the proposition that $g$ equals that value.

## Sources

- E. Mossel, S. Roch, A. Sly, "On the inference of large phylogenies with long branches: how long is too long?", *Bulletin of Mathematical Biology* 73(7) (2011), 1627–1644. <https://doi.org/10.1007/s11538-010-9584-6>; Definition 1 and the quoted passages of Sections 1 and 4 are in arXiv:1001.3480v1. <https://arxiv.org/abs/1001.3480v1>
- E. Mossel, "Reconstruction on trees: beating the second eigenvalue", *The Annals of Applied Probability* 11(1) (2001), 285–300. <https://doi.org/10.1214/aoap/998926994>
- E. Mossel, Y. Peres, "Information flow on trees", *The Annals of Applied Probability* 13(3) (2003), 817–844. <https://doi.org/10.1214/aoap/1060202828>
