# Reconstruction threshold and sequence-length phase transition for q-state Potts models

For the symmetric $q$-state channel on regular trees, Sly leaves open whether the Kesten–Stigum bound is the exact reconstruction threshold when $q=4$, and Mossel, Roch and Sly ask whether the sequence-length threshold for phylogenetic tree reconstruction under symmetric models on $q\ge 5$ states holds at the reconstruction threshold or elsewhere.

**Potts channel.** For $q\ge 2$ and $\lambda\in(-1/(q-1),1)$, $\lambda\ne 0$, the $q$-state Potts channel is

$$M_\lambda=\lambda I_q+\frac{1-\lambda}{q}J_q ,$$

with $J_q$ the all-ones matrix; its second eigenvalue is $\lambda$, and $\lambda>0$ is the ferromagnetic case. Broadcast a uniform root state down the complete $d$-ary tree of depth $n$, $d\ge 2$, applying $M_\lambda$ independently on each edge. Reconstruction is solvable if the leaf configurations at depth $n$ retain information on the root state as $n\to\infty$ (the total-variation distance between leaf laws for two root states stays bounded away from $0$). Following Sly, $\lambda^+(d)$ denotes the ferromagnetic reconstruction threshold; the Kesten–Stigum bound gives solvability whenever $d\lambda^2>1$, so $\lambda^+(d)\le d^{-1/2}$.

**Phylogenetic reconstruction.** In the $q$-state symmetric substitution model a phylogeny with branch lengths $\tau(e)$ uses the rate matrix with equal off-diagonal entries; $g_{\mathrm{Lin}}$ and $g_{\mathrm{ML}}$ denote the critical maximal branch lengths of linear and of optimal ancestral state reconstruction, and phylogenetic tree reconstruction (PTR) asks for the topology of an $n$-leaf tree from i.i.d. sites. For a precise version fix $0<f\le g$ and ask for recovery of the topology with high probability, uniformly over the binary trees with all branch lengths in $[f,g]$, and state every further restriction on the trees. The threshold in question is then one for $g$. A positive $f$ is needed, because the different resolutions of an internal edge give the same law of the sites in the limit as its length tends to $0$. This is a question about topologies from many sites, unlike the estimation of the root state on homogeneous trees that defines $g_{\mathrm{ML}}$.

**Questions.** (a) For $q=4$ and large $d$, is $\lambda^+(d)=d^{-1/2}$? (b) For symmetric models on $q\ge 5$ states, where $g_{\mathrm{ML}}>g_{\mathrm{Lin}}$, is the threshold of maximal branch length below which PTR succeeds from $O(\log n)$ sites equal to $g_{\mathrm{ML}}$, to $g_{\mathrm{Lin}}$, or to another value?

## What would settle it

For (a): a proof that the Kesten–Stigum bound is sharp for the 4-state Potts model on $d$-ary trees for all sufficiently large $d$, or a proof that for arbitrarily large $d$ reconstruction is solvable for some $\lambda>0$ with $d\lambda^2<1$. For (b): an identification of the PTR threshold for symmetric models with $q\ge 5$, with an algorithm using $O(\log n)$ sites below it and a polynomial lower bound above it.

## Status

Status (as of 2026-12-12): Open problem as posed by Sly (2011, Section 1.3) and by Mossel, Roch and Sly (2011, Section 1). This page records the cited open problem and asserts no theorem or independent status certification beyond the cited sources.

Sly proves that the Kesten–Stigum bound is sharp for $q=3$ and large $d$ and is not tight for $q\ge5$. For large $d$ this leaves only $q=4$ open, which his proof shows to be a critical case (Section 1.3 of the arXiv version). For symmetric models on $q\ge5$ states, Mossel, Roch and Sly ask whether the threshold for PTR is $g_{\mathrm{ML}}$, the threshold for ancestral state reconstruction, or $g_{\mathrm{Lin}}$, or another value; they prove that PTR needs polynomially many sites above $g_{\mathrm{ML}}$ and give $O(\log n)$-site reconstruction for some branch lengths strictly between $g_{\mathrm{Lin}}$ and $g_{\mathrm{ML}}$. General reversible rate matrices are recorded on the page on the reconstruction threshold for general time-reversible models.

## Depends on

None.

## Proof depends on

None.

## Expansion

This node still needs breaking down before it is a single statement task: it carries two separately posed questions, and the second asks for an unknown threshold value rather than a yes/no claim. Planned pages: (1) the $q$-state Potts channel, the broadcast process on the complete $d$-ary tree, solvability of reconstruction and the ferromagnetic threshold $\lambda^+(d)$; (2) the yes/no proposition that, for $q=4$, there is $d_0$ with $\lambda^+(d)=d^{-1/2}$ for all $d\ge d_0$; (3) the symmetric $q$-state substitution model on binary phylogenies, the thresholds $g_{\mathrm{Lin}}$ and $g_{\mathrm{ML}}$ and the sequence-length requirement of topology reconstruction, uniform over trees with branch lengths in $[f,g]$ for fixed $f>0$; (4) for $q\ge 5$, the two competing yes/no propositions that the logarithmic-to-polynomial transition occurs at $g_{\mathrm{ML}}$, respectively at $g_{\mathrm{Lin}}$.

## Sources

- A. Sly, "Reconstruction for the Potts model", *The Annals of Probability* 39(4) (2011), 1365–1406. <https://doi.org/10.1214/10-AOP584>; the case $q=4$ is in Section 1.3 of arXiv:0811.1208v1, posted as "Reconstruction of symmetric Potts models". <https://arxiv.org/abs/0811.1208v1>
- E. Mossel, S. Roch, A. Sly, "On the inference of large phylogenies with long branches: how long is too long?", *Bulletin of Mathematical Biology* 73(7) (2011), 1627–1644. <https://doi.org/10.1007/s11538-010-9584-6>; the question on the PTR threshold is in Section 1 of arXiv:1001.3480v1. <https://arxiv.org/abs/1001.3480v1>
