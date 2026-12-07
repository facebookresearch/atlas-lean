# SNPR distance between PR distance and twice it

This page compares two rearrangement distances on rooted binary phylogenetic networks. The prune and regraft (PR) distance may prune an edge at its head or its tail. The subnetwork prune and regraft (SNPR) distance prunes only at tails.

**Setting.** Let $\mathcal{N}_n$ be the rooted binary phylogenetic networks on leaves $X = [n] = \{1,\dots,n\}$. These are rooted directed acyclic graphs whose vertices are the root $\rho$ (in-degree zero, out-degree one), leaves (in-degree one, out-degree zero) bijectively labelled by $X$, inner tree vertices (in-degree one, out-degree two) and reticulations (in-degree two, out-degree one). The tree vertices are the inner tree vertices, the leaves and the root. Following Bordewich, Linz and Semple (2017), networks may have parallel edges (two distinct edges joining the same pair of vertices).

**Prune and regraft.** A reticulation edge is an edge whose head is a reticulation. A **prune and regraft (PR)** operation on an edge $e = (u,v)$ is one of three kinds. PR$^0$ prunes $e$ at its tail (if $u$ is a tree vertex) or at its head (if $v$ is a reticulation) and regrafts it to a subdivision of another admissible edge. PR$^+$ adds a new reticulation edge. PR$^-$ deletes a reticulation edge $(u,v)$ with $u$ a tree vertex and $v$ a reticulation. The **PR distance** $d_{\mathrm{PR}}(N,N')$ is the length of a shortest sequence $N = N_0, N_1, \dots, N_k = N'$ of networks in $\mathcal{N}_n$ in which each $N_i$ is obtained from $N_{i-1}$ by one PR operation. SNPR (subnetwork prune and regraft) moves prune only at tails or add and delete reticulation edges. So they are the PR operations other than a PR$^0$ that prunes at a head. The **SNPR distance** $d_{\mathrm{SNPR}}(N,N')$ is defined like $d_{\mathrm{PR}}$, but with SNPR moves.

**Lemma.** For all $N, N' \in \mathcal{N}_n$, with both distances evaluated at $(N,N')$,

$$d_{\mathrm{PR}} \le d_{\mathrm{SNPR}} \le 2\,d_{\mathrm{PR}}.$$

## Expansion

The SNPR bound $d_{\mathrm{SNPR}} \le 2\,d_{\mathrm{PR}}$ follows because a head PR$^0$ can be simulated by two SNPR moves (delete and re-add a reticulation edge).

## Sources

- Jonathan Klawitter, "The agreement distance of rooted phylogenetic networks", Discrete Mathematics & Theoretical Computer Science 21(3) (2019); arXiv:1806.05800, Lemma 5.4, <https://doi.org/10.48550/arXiv.1806.05800>. Published version: Discrete Mathematics & Theoretical Computer Science, Vol. 21 no. 3 , Graph Theory (May 23, 2019) dmtcs:4593, <https://doi.org/10.23638/DMTCS-21-3-19>.
