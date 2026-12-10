# n-lineage probability recursion for an MBT

This page concerns a species tree grown by a Markovian binary tree. It asks how to compute, for each starting phase and each positive whole number of lineages, the probability that the tree has exactly that many extant lineages at a given time.

**Markovian binary tree (MBT).** Each branch of a species tree evolves independently through finitely many phases $1,\dots,m$ of a continuous-time Markov chain with an absorbing state, starting from an initial phase distribution $\alpha$. In phase $i$ it changes phase to $j$ at rate $(D_0)_{ij}$, goes extinct at rate $d_i$, and speciates at rate $B_{i,jk}$, moving itself to phase $k$ while the daughter branch starts in phase $j$. Write $\mathbf D_0 = ((D_0)_{ij})$ for the $m\times m$ matrix of phase-change rates and $\mathbf B = (B_{i,jk})$ for the $m\times m^2$ matrix of speciation rates. The symbol $\otimes$ is the Kronecker product of vectors, indexed by phase pairs $(j,k)$, so $\mathbf B(\mathbf x\otimes\mathbf y)$ is the $m$-vector that weights by the rates $B_{i,jk}$ the products of an entry of $\mathbf x$ and an entry of $\mathbf y$ for the two branches leaving a speciation. $\mathbf 1$ is the vector of ones, and $\mathbb 1\{n=1\}$ is $1$ when $n=1$ and $0$ otherwise. $\mathbf E(t)$ is the vector whose $i$-th entry is the probability that the tree started by one branch in phase $i$ is extinct by time $t$. For $n \ge 0$, $\mathbf D^{(n)}(t)$ is the vector whose $i$-th entry is the probability that a tree started by one branch in phase $i$ has exactly $n$ extant lineages at time $t$. So $\mathbf D^{(0)}(t) = \mathbf E(t)$, and this is only notation for the extinction terms below: the zero-lineage vector satisfies the extinction equation, not the recursion.

**Lemma.** ($n$ surviving lineages.) With $\mathbf D^{(0)}(t) = \mathbf E(t)$, the probability vectors $\mathbf D^{(n)}(t)$ of exactly $n$ extant lineages satisfy, for every integer $n \ge 1$,
$$\frac{d\mathbf D^{(n)}}{dt} = \mathbf D_0\mathbf D^{(n)} + \mathbf B\big(\mathbf D^{(0)}\otimes\mathbf D^{(n)} + \mathbf D^{(n)}\otimes\mathbf D^{(0)}\big) + \sum_{n_L=1}^{n-1}\mathbf B\big(\mathbf D^{(n_L)}\otimes\mathbf D^{(n-n_L)}\big),\qquad \mathbf D^{(n)}(0) = \mathbb 1\{n=1\}\mathbf 1.$$

## Proof sketch

The equations come from a first-step (backward Kolmogorov) decomposition on the first event of the root branch: a phase change keeps one branch, and a speciation splits the tree into two independent subtrees whose outcomes combine through the Kronecker product.

## Sources

- Albert Ch. Soewongsono, Jiahao Diao, Tristan Stark, Amanda E. Wilson, David A. Liberles, Barbara R. Holland and Małgorzata M. O’Reilly, "Matrix-analytic Methods for the Evolution of Species Trees, Gene Trees, and Their Reconciliation", *Methodology and Computing in Applied Probability* 27 (2025), 9, <https://doi.org/10.1007/s11009-025-10135-z>. Preprint version: arXiv:2309.06447 (2023), Section 3, Lemma 2, <https://doi.org/10.48550/arXiv.2309.06447>.
