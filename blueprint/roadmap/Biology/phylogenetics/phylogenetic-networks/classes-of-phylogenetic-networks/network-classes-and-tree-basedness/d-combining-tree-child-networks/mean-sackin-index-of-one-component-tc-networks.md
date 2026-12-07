# Mean Sackin index of one-component TC networks

This page is about the Sackin index of a one-component $d$-combining tree-child (TC) network drawn uniformly at random among those with $n$ leaves. It answers the question of the order of growth of the mean of this index as $n$ tends to infinity.

**Setting.** A rooted phylogenetic network with $n$ labeled leaves is *$d$-combining* ($d \ge 2$) if every internal vertex is either a tree vertex (indegree $1$, outdegree $2$) or a reticulation (indegree $d$, outdegree $1$); $d = 2$ is the usual bicombining case. It is *tree-child* if every non-leaf vertex has a child that is not a reticulation, and *one-component* if every reticulation is immediately followed by a leaf. A *uniformly random* one-component network with $n$ leaves is one drawn with equal probability from the finite set of all one-component $d$-combining tree-child networks with $n$ leaves.

**Notation.** For a leaf $\ell$ of a network $N$, the *longest root-to-leaf path length* of $\ell$ is the number of edges of a longest directed path in $N$ from the root to $\ell$. The *Sackin index* $S(N)$ is the sum of these lengths over all leaves of $N$. For $d \ge 2$ and $n \ge 1$, $S^{(d)}_n$ is the random variable $S(N)$ where $N$ is a uniformly random one-component $d$-combining tree-child network with $n$ leaves, and $\mathbb{E}(S^{(d)}_n)$ is its expected value, that is, the average of $S(N)$ over all such networks. For positive sequences, $a_n = \Theta(b_n)$ means that there are constants $0 < c \le C$ with $c\,b_n \le a_n \le C\,b_n$ for all large $n$.

**Theorem.** With $S$ the Sackin index (sum over leaves of the longest root-to-leaf path length), a uniformly random one-component network has $\mathbb{E}(S^{(2)}_n) = \Theta(n^{7/4})$ and $\mathbb{E}(S^{(d)}_n) = \Theta(n^2)$ for $d \ge 3$.

## Sources

- Yu-Sheng Chang, Michael Fuchs, Hexuan Liu, Michael Wallner and Guan-Ru Yu, "Enumerative and distributional results for d-combining tree-child networks", arXiv:2209.03850 (2022), Theorem 2.10 (Section 2.3), <https://doi.org/10.48550/arXiv.2209.03850>. Published version: Advances in Applied Mathematics 157 (2024) 102704, <https://doi.org/10.1016/j.aam.2024.102704>.
