# Single-lineage probability ODE for an MBT

This page concerns a species tree grown by a Markovian binary tree. It asks how to compute, for each starting phase, the probability that the tree has exactly one extant lineage at a given time. This quantity is the likelihood of an external branch of a reconstructed tree.

**Markovian binary tree (MBT).** Each branch of a species tree evolves independently through phases $\{1,\dots,n\}$ of a continuous-time Markov chain with an absorbing state, starting from an initial phase distribution $\alpha$. In phase $i$ it changes phase to $j$ at rate $(D_0)_{ij}$, goes extinct at rate $d_i$, and speciates at rate $B_{i,jk}$, moving itself to phase $k$ while the daughter branch starts in phase $j$ (so $B_{i,jk} = (D_1)_{ik}P_{j,ik}$, where $(D_1)_{ik}$ is the rate at which a branch in phase $i$ speciates and moves to phase $k$, and $P_{j,ik}$ is the probability that the daughter starts in phase $j$ given that transition). Write $\mathbf D_0 = ((D_0)_{ij})$ for the $n\times n$ matrix of phase-change rates, $e^{\mathbf D_0t}$ for its matrix exponential, and $\mathbf B = (B_{i,jk})$ for the $n\times n^2$ matrix of speciation rates. The symbol $\otimes$ is the Kronecker product of vectors, indexed by phase pairs $(j,k)$, so $\mathbf B(\mathbf x\otimes\mathbf y)$ is the $n$-vector that weights by the rates $B_{i,jk}$ the products of an entry of $\mathbf x$ and an entry of $\mathbf y$ for the two branches leaving a speciation. $\mathbf 1$ is the vector of ones. $\mathbf E(t) = (E_i(t))$, where $E_i(t)$ is the probability that the tree started by one branch in phase $i$ is extinct by time $t$. For probabilities $D^{(1)}_i(t)$ indexed by the starting phase $i$, $\mathbf D^{(1)}(t)$ is the vector $(D^{(1)}_i(t))$.

**Lemma.** (One surviving lineage.) Let $D^{(1)}_i(t)$ be the probability that a tree started in phase $i$ has exactly one extant lineage at time $t$. Then $\mathbf D^{(1)}(t)$ solves
$$\frac{d\mathbf D^{(1)}(t)}{dt} = \mathbf D_0\mathbf D^{(1)}(t) + \mathbf B\big(\mathbf E(t)\otimes\mathbf D^{(1)}(t)\big) + \mathbf B\big(\mathbf D^{(1)}(t)\otimes\mathbf E(t)\big), \qquad \mathbf D^{(1)}(0) = \mathbf 1,$$
equivalently $\mathbf D^{(1)}(t) = e^{\mathbf D_0t}\mathbf 1 + \int_0^t e^{\mathbf D_0(t-u)}\mathbf B\big(\mathbf E(u)\otimes\mathbf D^{(1)}(u) + \mathbf D^{(1)}(u)\otimes\mathbf E(u)\big)du$.

## Proof sketch

The equation comes from a first-step (backward Kolmogorov) decomposition on the first event of the root branch: a phase change keeps one branch, and a speciation splits the tree into two independent subtrees whose outcomes combine through the Kronecker product. With one surviving lineage, one subtree must survive with a single lineage and the other must go extinct, which gives the two cross terms.

## Sources

- Albert Ch. Soewongsono, Jiahao Diao, Tristan Stark, Amanda E. Wilson, David A. Liberles, Barbara R. Holland and Małgorzata M. O’Reilly, "Matrix-analytic Methods for the Evolution of Species Trees, Gene Trees, and Their Reconciliation", *Methodology and Computing in Applied Probability* 27 (2025), 9, <https://doi.org/10.1007/s11009-025-10135-z>. Preprint version: arXiv:2309.06447 (2023), Section 3, Lemma 1, <https://doi.org/10.48550/arXiv.2309.06447>.
