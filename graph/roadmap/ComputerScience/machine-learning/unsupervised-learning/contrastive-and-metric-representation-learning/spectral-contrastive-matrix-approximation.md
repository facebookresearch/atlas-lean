# Spectral contrastive loss as a matrix approximation objective

Let $\bar A$ be the normalized adjacency matrix of a population augmentation graph on $N$ vertices $X$ with degrees $w_x$. Fix an integer $k\ge 1$. To each $f:X\to\mathbb R^k$ associate the matrix $F\in\mathbb R^{N\times k}$ whose row at $x$ is $\sqrt{w_x}\,f(x)^\top$.

For the squared Frobenius norm $\|M\|_F^2=\sum_{i,j}M_{ij}^2$, the exact change of objective is

$$
\|\bar A-FF^\top\|_F^2=\mathcal L(f)+\|\bar A\|_F^2.
$$

## Depends on

- [Population augmentation graph](population-augmentation-graph.md)
- [Population spectral contrastive loss](population-spectral-contrastive-loss.md)
- [Squared Frobenius norm](../../../../Probability/linear-models-multivariate/principal-component-analysis/frob-sq-eq-norm-sq.md)

## Proof depends on

None.

## Sources

- J. Z. HaoChen, C. Wei, A. Gaidon and T. Ma, [*Provable Guarantees for Self-Supervised Deep Learning with Spectral Contrastive Loss*](https://proceedings.neurips.cc/paper_files/paper/2021/file/27debb435021eb68b3965290b5e24c49-Paper.pdf), Advances in Neural Information Processing Systems 34 (2021), §3.2, equations (4) and (6), Lemma 3.2, pp. 5–6.
- HaoChen et al., [NeurIPS 2021 supplement](https://proceedings.neurips.cc/paper_files/paper/2021/file/27debb435021eb68b3965290b5e24c49-Supplemental.zip), `supp/main.pdf`, §C.1, equation (7), p. 15 (the constant term).
