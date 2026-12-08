# Extinction probabilities of MBT species trees

This page concerns a species tree grown by a Markovian binary tree, a branching model in which each branch moves through phases. It asks which equations the probability of extinction of the tree started by one branch satisfies, both by a given time and in the long run.

**Markovian binary tree (MBT).** Each branch of a species tree evolves independently through phases $\{1,\dots,n\}$ of a continuous-time Markov chain with an absorbing state, starting from an initial phase distribution $\alpha$. In phase $i$ it changes phase to $j$ at rate $(D_0)_{ij}$, goes extinct at rate $d_i$, and speciates at rate $B_{i,jk}$, moving itself to phase $k$ while the daughter branch starts in phase $j$ (so $B_{i,jk} = (D_1)_{ik}P_{j,ik}$, where $(D_1)_{ik}$ is the rate at which a branch in phase $i$ speciates and moves to phase $k$, and $P_{j,ik}$ is the probability that the daughter starts in phase $j$ given that transition). Write $\mathbf D_0 = ((D_0)_{ij})$ for the $n\times n$ matrix of phase-change rates, $(-\mathbf D_0)^{-1}$ for the inverse of $-\mathbf D_0$, $\mathbf d = (d_i)$ for the vector of extinction rates and $\mathbf B = (B_{i,jk})$ for the $n\times n^2$ matrix of speciation rates. The symbol $\otimes$ is the Kronecker product of vectors, indexed by phase pairs $(j,k)$, so $\mathbf B(\mathbf x\otimes\mathbf y)$ is the $n$-vector that weights by the rates $B_{i,jk}$ the products of an entry of $\mathbf x$ and an entry of $\mathbf y$ for the two branches leaving a speciation. $\mathbf 0$ is the vector of zeros.

**Theorem.** Let $E_i(t)$ be the probability that the tree started by one branch in phase $i$ is extinct by time $t$, and $\mathbf E(t) = (E_i(t))$. Then
$$\frac{d\mathbf E(t)}{dt} = \mathbf d + \mathbf D_0\mathbf E(t) + \mathbf B\big(\mathbf E(t)\otimes\mathbf E(t)\big), \qquad \mathbf E(0) = \mathbf 0,$$
and the ultimate extinction vector $\mathbf E = \lim_{t\to\infty}\mathbf E(t)$ is the minimal nonnegative solution of $\mathbf E = (-\mathbf D_0)^{-1}\mathbf d + (-\mathbf D_0)^{-1}\mathbf B(\mathbf E\otimes\mathbf E)$.

## Proof sketch

The equations come from a first-step (backward Kolmogorov) decomposition on the first event of the root branch: a phase change keeps one branch, extinction contributes $\mathbf d$, and a speciation splits the tree into two independent subtrees whose outcomes combine through the Kronecker product.

## Sources

- Albert Ch. Soewongsono, Jiahao Diao, Tristan Stark, Amanda E. Wilson, David A. Liberles, Barbara R. Holland and Małgorzata M. O’Reilly, "Matrix-analytic Methods for the Evolution of Species Trees, Gene Trees, and Their Reconciliation", *Methodology and Computing in Applied Probability* 27 (2025), 9, <https://doi.org/10.1007/s11009-025-10135-z>. Preprint version: arXiv:2309.06447 (2023), Section 3, the differential equation for E(t) and the minimal nonnegative solution characterization of its limit E, credited there to [2009HLR], <https://doi.org/10.48550/arXiv.2309.06447>.
