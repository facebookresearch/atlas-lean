# Effective gene network from the Schur complement

This page asks what the matrix that steady-state perturbation experiments identify says about regulation in a gene network when some species are not observed. It asks which links between observed species that matrix can show.

**Setting.** A regulatory system $\dot z = f(z) + (u, 0)$ with observed species $x \in \mathbb{R}^N$, unobserved species $y \in \mathbb{R}^M$ and a constant perturbation $u \in \mathbb{R}^N$ acting only on observed species is linearized at a stable steady state. Here $z = (x, y)$ is the vector of species concentrations and $f$ is the nonlinear system dynamics. Up to noise, the steady-state shift $(x,y)$ (the difference between the perturbed and the unperturbed steady state) caused by a small constant perturbation satisfies

$$\begin{pmatrix} u \\ 0 \end{pmatrix} = \begin{pmatrix} A & B\\ C & D\end{pmatrix}\begin{pmatrix} x\\ y\end{pmatrix}$$

(signs absorbed into the blocks), with $A \in \mathbb{R}^{N\times N}$, $B \in \mathbb{R}^{N\times M}$, $C \in \mathbb{R}^{M\times N}$, $D \in \mathbb{R}^{M\times M}$ and $D$ nonsingular. Eliminating $y$ gives

$$u = \tilde A\,x, \qquad \tilde A = A - B D^{-1} C,$$

so perturbation data on observed species identify the Schur complement $\tilde A$, not $A$.

The full network is the directed graph whose vertices are the $N$ observed and the $M$ unobserved species. It has an edge from a species $q$ to a species $p$ iff the entry of the block matrix $\begin{pmatrix} A & B\\ C & D\end{pmatrix}$ in the row of $p$ and the column of $q$ is nonzero. For observed species $i, j \in \{1, \dots, N\}$, a direct regulation $j \to i$ means $A_{ij} \ne 0$. The interior vertices of a path are all its vertices other than its first and its last.

**Proposition (effective network).** If $\tilde A_{ij} \ne 0$, then in the full network either there is a direct regulation $j \to i$ between observed species, or there is a path from observed species $j$ to observed species $i$ whose interior vertices are all unobserved. The converse fails: contributions of several such paths can cancel, and $\tilde A$ determines neither $A,B,C,D$ nor the number $M$ of unobserved species.

## Expansion

$\tilde A_{ij} = A_{ij} - \sum_{k,l} B_{ik}(D^{-1})_{kl}C_{lj}$. A nonzero summand needs an edge from observed $j$ to unobserved $l$ ($C_{lj}\ne 0$), a path inside the unobserved subnetwork from $l$ to $k$, and an edge from $k$ to observed $i$ ($B_{ik} \ne 0$). The path from $l$ to $k$ comes from the inverse-support lemma applied to $W = D$: a nonzero entry $(W^{-1})_{kl}$ of the inverse of a nonsingular matrix $W$ needs a directed path from $l$ to $k$ in the graph of $W$. If no such path and no direct edge exist, every term vanishes. Sparse Bayesian network inference from perturbation experiments therefore recovers this effective network.

## Sources

- F. Steinke, M. Seeger, K. Tsuda, "Experimental design for efficient identification of gene regulatory networks using sparse Bayesian models", BMC Systems Biology 1 (2007) 51, Methods, section "Unobserved variables", claim that $\tilde A$ encodes an effective gene network, proved after Lemma 1, <https://doi.org/10.1186/1752-0509-1-51>, PMCID PMC2233642.
