# Convergence of the discrete cophenetic index

This page concerns the discrete cophenetic index of a Yule tree shape, which counts edges instead of time, scaled by the number of pairs of tips. It asks how this scaled index behaves as the tree grows tip by tip.

Let $\mathcal{T}_n$ be a Yule (pure-birth) tree conditioned on $n$ contemporary tips and including the root edge from the origin. For tips $i\ne j$ let $\tilde\phi^{(n)}_{ij}$ be the number of edges from the origin to the most recent common ancestor of $i$ and $j$. The discrete cophenetic index $\tilde\Phi^{(n)}$ counts edges instead of time (the total cophenetic index of the tree shape):

$$\tilde\Phi^{(n)} = \sum_{1\le i<j\le n}\tilde\phi^{(n)}_{ij}.$$

For $n\ge2$, the scaled discrete cophenetic index $\tilde W_n$ is the discrete index divided by the number $\binom{n}{2}$ of pairs of tips:

$$\tilde W_n=\binom{n}{2}^{-1}\tilde\Phi^{(n)}.$$

The submartingale property is meant with respect to the tree-growth filtration, whose $n$-th $\sigma$-algebra contains all the information on the Yule tree with $n$ tips.

**Theorem.** $(\tilde W_n)_{n\ge2}$ is likewise a submartingale converging almost surely and in $L^2$.

## Sources

- K. Bartoszek, *Exact and approximate limit behaviour of the Yule tree's cophenetic index*, arXiv:1703.08954 (Theorem 2.7). <https://doi.org/10.48550/arXiv.1703.08954> Published version: Mathematical Biosciences 303:26-45, 2018, <https://doi.org/10.1016/j.mbs.2018.05.005>.
