# Sparsest partition of the population augmentation graph

Let $G$ be the population augmentation graph on $X$ with edge weights $w_{xx'}$ and positive degrees $w_x$. For a nonempty set $S\subseteq X$, its Dirichlet conductance is

$$
\phi_G(S)=\frac{\sum_{x\in S,\,x'\in X\setminus S}w_{xx'}}{\sum_{x\in S}w_x}.
$$

For an integer $2\le m\le |X|$, the sparsest $m$-partition value is

$$
\rho_m=\min_{(S_1,\ldots,S_m)}\max_{1\le i\le m}\phi_G(S_i),
$$

where the parts are nonempty and pairwise disjoint and their union is all of $X$.

## Depends on

- [Population augmentation graph](population-augmentation-graph.md)

## Proof depends on

None.

## Sources

- J. Z. HaoChen, C. Wei, A. Gaidon and T. Ma, [*Provable Guarantees for Self-Supervised Deep Learning with Spectral Contrastive Loss*](https://proceedings.neurips.cc/paper_files/paper/2021/file/27debb435021eb68b3965290b5e24c49-Paper.pdf), Advances in Neural Information Processing Systems 34 (2021), §3.3, Definitions 3.3 and 3.4, p. 6.
