# Generic identifiability of large-cycle K2P and K3P network models

**Networks.** A phylogenetic network on $[n]$ is a rooted acyclic digraph without parallel edges whose root has out-degree two, whose leaves are $[n]$, and whose other vertices have in/out-degree $(1,2)$ or $(2,1)$. A *$k$-cycle network* is a semi-directed network with a single reticulation vertex lying on a cycle of length $k$, obtained by attaching binary trees to the vertices of a $k$-cycle; *large-cycle networks* are the $k$-cycle networks with $k\ge4$. Under a group-based model, the network model $V_N$ is the Zariski closure of the image of $\psi_N = \lambda\psi_{T_1} + (1-\lambda)\psi_{T_2}$, $\lambda \in [0,1]$, where $T_1, T_2$ are obtained by deleting either reticulation edge and each $\psi_{T_i}$ uses the edge parameters $T_i$ inherits from $N$ (shared edges carry the same parameters). Unlike the 2-tree mixture model, the parameters of the two trees are not independent. The states are the elements of $G=\mathbb{Z}_2\times\mathbb{Z}_2$ and the root distribution is uniform. Each edge $e$ carries a transition matrix $M^e_{g,h}=f_e(h-g)$ with $f_e\ge0$ and $\sum_{g\in G}f_e(g)=1$; K2P also requires $f_e(1,0)=f_e(1,1)$ (equal transversion probabilities), and K3P imposes no further condition. $V_N$ is the Zariski closure in complex coordinates, and $\dim$ is the Krull dimension of its complex coordinate ring, the empty set having dimension $-\infty$.

**Theorem.** For the Kimura 2-parameter (K2P) and Kimura 3-parameter (K3P) models, the semi-directed network parameter of large-cycle network models is generically identifiable: for distinct $n$-leaf large-cycle networks $N_1,N_2$,

$$\dim(V_{N_1}\cap V_{N_2})<\min(\dim V_{N_1},\dim V_{N_2}).$$


## Sources

- B. Hollering, S. Sullivant, "Identifiability in phylogenetics using algebraic matroids", arXiv:1909.13754 (2019), <https://doi.org/10.48550/arXiv.1909.13754>. Section 5 (Definitions 5.1, 5.2, 5.5, 5.6; Lemmas 5.7–5.9; Corollary 5.10; the Remark after Corollary 5.10).
