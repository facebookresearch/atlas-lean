# Grafting property of the B2 index

This page asks how the $B_2$ index changes when one finite phylogenetic network is grafted onto a leaf of another one. The answer is given in terms of the indices of the two parts.

Let a finite phylogenetic network be a finite rooted directed acyclic graph whose sinks are its leaves $\mathcal{L}(G)$. The *directed random walk* on $G$ starts at the root and at each step moves to a uniformly chosen child of its current vertex until it reaches a leaf. Write $p_\ell$ for the probability that it ends at leaf $\ell$. The $B_2$ index of $G$ is the Shannon entropy (in bits) of this exit distribution, $B_2(G) = -\sum_{\ell \in \mathcal{L}(G)} p_\ell \log_2 p_\ell$.

**Proposition (grafting property).** Let $G_1, G_2$ be finite phylogenetic networks and let $G$ be obtained by identifying a leaf $\ell$ of $G_1$ with the root of $G_2$. Then

$$B_2(G) = B_2(G_1) + p_\ell\, B_2(G_2),$$

where $p_\ell$ is the probability that the directed random walk on $G_1$ ends in $\ell$.

## Expansion

The grafting property is the chain rule for entropy: the exit leaf in $G$ is determined by first running the walk in $G_1$ and then, if it reaches $\ell$, running an independent walk in $G_2$; refining the block $\{\ell\}$ of the exit partition adds $p_\ell$ times the conditional entropy.

## Sources

- François Bienvenu, Jean-Jil Duchamps, Michael Fuchs and Tsan-Cheng Yu, "The $B_2$ index of galled trees", Advances in Applied Probability (2026), 1–44, <https://doi.org/10.1017/apr.2026.10070>; numbering as in arXiv:2407.19454v2: Proposition 1.3.
