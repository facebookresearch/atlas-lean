# Convergence of the continuous cophenetic index

This page concerns the continuous cophenetic index of a Yule tree, scaled by the number of pairs of tips. It asks how this scaled balance index behaves as the tree grows tip by tip.

Let $\mathcal{T}_n$ be a Yule (pure-birth) tree with speciation rate $\lambda=1$, conditioned on $n$ contemporary tips and including the root edge from the origin. For tips $i\ne j$ let $\phi^{(n)}_{ij}$ be the time from the origin to the most recent common ancestor of $i$ and $j$, and define the **continuous cophenetic index** and its scaled version

$$\Phi^{(n)} = \sum_{1\le i<j\le n}\phi^{(n)}_{ij}, \qquad W_n = \binom{n}{2}^{-1}\Phi^{(n)}.$$

The tree-growth filtration is $(\mathcal{F}_n)_{n\ge2}$, where $\mathcal{F}_n$ is the $\sigma$-algebra that contains all the information on the Yule tree with $n$ tips. We write $W_\infty$ for the limit $\lim_{n\to\infty}W_n$ of the sequence $(W_n)_{n\ge2}$.

**Theorem.** $(W_n)_{n\ge2}$ is a positive submartingale (with respect to the tree-growth filtration) that converges almost surely and in $L^2$ to a random variable $W_\infty$ with finite first and second moments.

## Expansion

1. Adding a tip increases $\binom{n}{2}$ and the sum by comparable amounts, and conditioning on the past shows $\mathbb{E}[W_{n+1}\mid\mathcal{F}_n]\ge W_n$.
2. The exact second moment is bounded uniformly in $n$ ($\mathrm{Var}\,W_n\to(2\pi^2-9)/9$), so the $L^2$-bounded submartingale converges almost surely and in $L^2$.

## Sources

- K. Bartoszek, *Exact and approximate limit behaviour of the Yule tree's cophenetic index*, arXiv:1703.08954 (Theorem 2.4). <https://doi.org/10.48550/arXiv.1703.08954> Published version: Mathematical Biosciences 303:26-45, 2018, <https://doi.org/10.1016/j.mbs.2018.05.005>.
