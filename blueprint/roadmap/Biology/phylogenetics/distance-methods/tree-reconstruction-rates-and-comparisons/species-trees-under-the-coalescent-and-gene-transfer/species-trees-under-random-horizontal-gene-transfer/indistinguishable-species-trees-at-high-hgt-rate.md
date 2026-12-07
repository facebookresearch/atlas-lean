# Indistinguishable species trees at high HGT rate

This page is about the limit of recovering a rooted ultrametric species phylogeny from gene trees that random horizontal gene transfer (HGT) has scrambled. It asks whether a logarithmic number of genes can still tell species phylogenies apart when each branch carries a large constant transfer rate.

**Model.** Let $T_s$ be a rooted binary ultrametric species phylogeny (all leaves contemporaneous) on $n$ leaves with branch durations $\tau(e)$. Two points of $T_s$ are *contemporaneous* if they are at the same time distance from the root. Each branch $e$ carries an HGT rate $\lambda(e)$, and the substitution rate $\mu$ is the same constant on all branches and genes. A gene tree $T_g$ is generated as follows. Recipient locations are a Poisson process of rate $\lambda(e)$ along each branch. For a recipient $x$, a donor $y$ is chosen uniformly among the locations contemporaneous with $x$. Processing events chronologically from the root, each transfer is an SPR move that prunes the gene subtree below $x$ and regrafts it at $y$. Each gene-tree edge, which maps to a (partial) species branch over a time interval of length $\ell$, gets length $\mu\,\ell$, so gene trees are ultrametric. The data are $N$ independent gene trees.

**Bounded-rates model.** Constants $0\le\rho_\lambda\le1$, $0<\rho_\tau\le1$, $0<\bar\tau,\bar\lambda<\infty$ with, for all branches $e$, $\rho_\lambda\bar\lambda \le \lambda(e)\le\bar\lambda$ and $\underline\tau := \rho_\tau\bar\tau\le\tau(e)\le\bar\tau$.

**Notation.** $N = O(\log n)$ means $N \le C\log n$ for some constant $C$.

**Theorem.** (Impossibility at high HGT rate.) With $N = O(\log n)$ genes, there are constants $\rho_\tau,\rho_\lambda,\bar\tau$ and a constant $\bar\lambda$ large enough such that for every $n$ there are two species phylogenies that produce the same $N$ gene trees with probability at least $1/2$.

## Expansion

The impossibility result couples two complete binary phylogenies that differ by swapping two subtrees of size $n^{1/3}$ at depth $\frac23\log_2 n$. With transfers only inside those subtrees at a large constant rate, each gene tree is identical under the two phylogenies with probability $1 - O(n^{-1/6})$, so $O(\log n)$ genes coincide simultaneously with probability at least $1/2$. Together with the reconstruction result at low HGT rate, this means that, up to a constant in the transfer rate, $\Theta(\log n)$ gene trees are what a constant rate of transfer per branch allows.

## Sources

- Constantinos Daskalakis, Sebastien Roch, "Species Trees from Gene Trees Despite a High Rate of Lateral Genetic Transfer: A Tight Bound", arXiv:1508.01962v1 (2015). Theorem 2 (Main result: Impossibility result). <https://arxiv.org/abs/1508.01962v1>. A later, unrefereed revision (v2, 2017) adds reconstruction from unrooted gene tree topologies and a stronger impossibility bound; those results are not stated here. Published version: "Species trees from gene trees despite a high rate of lateral genetic transfer: a tight bound (extended abstract)", Proceedings of the Twenty-Seventh Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2016), 1621–1630, <https://doi.org/10.1137/1.9781611974331.ch110>; the locator above refers to the arXiv version.
