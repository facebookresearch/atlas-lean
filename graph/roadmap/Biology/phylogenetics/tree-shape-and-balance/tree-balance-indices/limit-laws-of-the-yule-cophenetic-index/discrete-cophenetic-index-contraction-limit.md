# Discrete cophenetic index contraction limit

This page concerns the discrete cophenetic index of a Yule tree shape without the root edge, centred and scaled by $n^{-2}$. It asks which law describes its limit as the number of tips grows.

Let $\mathcal{T}_n$ be a Yule (pure-birth) tree conditioned on $n$ contemporary tips and including the root edge from the origin. For tips $i\ne j$ let $\tilde\phi^{(n)}_{ij}$ be the number of edges from the origin to the most recent common ancestor of $i$ and $j$. The discrete cophenetic index counts edges instead of time (the total cophenetic index of the tree shape):

$$\tilde\Phi^{(n)} = \sum_{1\le i<j\le n}\tilde\phi^{(n)}_{ij}.$$

Without branch lengths, let $\tilde\Phi^{(n)}_{\mathrm{NRE}} = \tilde\Phi^{(n)} - \binom{n}{2}$ be the discrete index without the root edge. At the root the tips split into two subtrees. Let $\tau$ be the limit of the proportion of tips in one of them, which is uniformly distributed on $[0,1]$. Let $Y'$ be a random variable with the same law as $Y$.

**Theorem.** The limit $Y$ of $n^{-2}\big(\tilde\Phi^{(n)}_{\mathrm{NRE}} - \mathbb{E}\tilde\Phi^{(n)}_{\mathrm{NRE}}\big)$ is the fixed point, among laws with mean $0$ and finite variance, of a Quicksort-type contraction: splitting the tips at the root by a uniform proportion $\tau$, $Y$ satisfies $Y\overset{d}{=}\tau^2Y+(1-\tau)^2Y'+\tfrac12-3\tau(1-\tau)$ with $Y,Y',\tau$ independent.

## Remarks

The source's claims beyond the statement above. Algorithm 1 (Significance testing) in Section 2, and Section 4: quantiles of these limits give a test of whether an observed tree is consistent with the pure-birth model.

## Sources

- K. Bartoszek, *Exact and approximate limit behaviour of the Yule tree's cophenetic index*, arXiv:1703.08954 (Section 3, Algorithm 1 (Significance testing) in Section 2, and Section 4). <https://doi.org/10.48550/arXiv.1703.08954> Published version: Mathematical Biosciences 303:26-45, 2018, <https://doi.org/10.1016/j.mbs.2018.05.005>.
