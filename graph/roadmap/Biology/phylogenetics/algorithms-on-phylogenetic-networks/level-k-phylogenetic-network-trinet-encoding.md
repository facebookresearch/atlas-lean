# Reconstruction of recoverable level-3 phylogenetic networks from trinets

Recoverable binary level-3 phylogenetic networks are not always encoded by their trinets, and van Iersel, Kole, Moulton and Nipius ask whether there exists a polynomial-time algorithm that constructs a level-3 network from its set of trinets, up to this lack of uniqueness.

**Networks and trinets.** Use the definitions of [trinets and cut-arc sets](../phylogenetic-networks/trinet-encoding-of-phylogenetic-networks/trinets-and-cut-arc-sets.md): binary phylogenetic networks on a taxon set $X$, recoverable networks (the lowest stable ancestor of $X$ is the root), the restriction of a network to a subset $A\subseteq X$, and the set $\mathrm{Tn}(N)$ of trinets, the restrictions to 3-element subsets. A network is level-$k$ if every biconnected component contains at most $k$ reticulations.

**Question.** Is there a polynomial-time algorithm that, given $\mathrm{Tn}(N)$ for a recoverable binary level-3 network $N$ on $X$, outputs a recoverable binary level-3 network $N'$ on $X$ with $\mathrm{Tn}(N')=\mathrm{Tn}(N)$?

## What would settle it

An algorithm running in time polynomial in $|X|$ and the number of input trinets that reconstructs a level-3 network from its trinets, with a proof that its output has the given trinet set; or a hardness result showing that no such polynomial-time algorithm exists unless P = NP.

## Status

Status (as of 2026-12-12): Open problem as posed by van Iersel, Kole, Moulton and Nipius (2022, Section 4 "Discussion"). This page records the cited open problem and asserts no theorem or independent status certification beyond the cited sources.

The source shows that level-3 networks are not necessarily encoded by their trinets (its Figure 1 gives two distinct level-3 networks with the same trinets) and writes that "it would be interesting to investigate if there is a polynomial-time algorithm for constructing level-3 networks from trinets modulo this symmetry"; it also asks whether a level-$k$ network is always encoded by its $(k+1)$-leaf subnetworks. For level 2 the same paper gives an $O(|\mathcal T|\,|X|+|X|^4)$ reconstruction algorithm. Encoding results for smaller classes are [trinets encode level-2 and tree-child networks](../phylogenetic-networks/trinet-encoding-of-phylogenetic-networks/trinets-encode-level-2-and-tree-child-networks.md) and [trinets encode orchard networks](../phylogenetic-networks/quartet-metrics-of-level-2-networks/network-reconstruction-and-rearrangement/encoding-phylogenetic-networks-by-subnetworks/trinets-encode-orchard-networks.md).

## Depends on

- [Trinets and cut-arc sets of a phylogenetic network](../phylogenetic-networks/trinet-encoding-of-phylogenetic-networks/trinets-and-cut-arc-sets.md)

## Proof depends on

None.

## Expansion

A formal statement defines binary rooted phylogenetic networks, recoverability via the lowest stable ancestor, restriction to a subset of taxa, trinets, and the level of a network. The open statement is the existence of a polynomial-time algorithm whose output, on input $\mathrm{Tn}(N)$ for any recoverable binary level-3 network $N$, is a recoverable binary level-3 network with the same trinet set.

## Sources

- L. van Iersel, S. Kole, V. Moulton, L. Nipius, "An algorithm for reconstructing level-2 phylogenetic networks from trinets", *Information Processing Letters* 178 (2022), 106300. <https://doi.org/10.1016/j.ipl.2022.106300>; Section 4 of arXiv:2109.11244v1. <https://arxiv.org/abs/2109.11244v1>
- L. van Iersel, V. Moulton, "Trinets encode tree-child and level-2 phylogenetic networks", *Journal of Mathematical Biology* 68(7) (2014), 1707–1729. <https://doi.org/10.1007/s00285-013-0683-5>
