# Skip connections and MLPs counteract pure-attention rank collapse

Adding position-wise $\lambda$-Lipschitz MLPs relaxes the pure-attention contraction threshold by $\lambda$, while adding residual skip connections admits parameterizations whose rank-one residual never decays below the input residual.

Consider modifying a depth-$L$ ($L \ge 1$) multi-head self-attention network with $H$ heads, key dimension $d_k \ge 1$, and head weight-norm product bound $\|W_{QK}^{(\ell, h)}\|_1 \|W_V^{(\ell, h)}\|_{1, \infty} \le \beta$:

1. **Position-wise MLPs alone (Dong, Cordonnier, and Loukas, Corollary 3.2).** If each self-attention layer is followed by a position-wise map $\mathrm{MLP}_\ell$ that is $\lambda$-Lipschitz with respect to $\|\cdot\|_{1, \infty}$ ($\lambda > 0$) without skip connections, the depth-$L$ residual satisfies

    $$
    \|\operatorname{res}(X^{(L)})\|_{1, \infty} \le \left(\frac{4 \beta H \lambda}{\sqrt{d_k}}\right)^{\frac{3^L - 1}{2}} \|\operatorname{res}(X^{(0)})\|_{1, \infty}^{3^L}.
    $$

    Thus MLPs shift the sufficient contraction threshold to $4 \beta H \lambda d_k^{-1/2} \|R_0\|_{1,\infty}^2 < 1$ (where $R_0 = \operatorname{res}(X^{(0)})$): whenever $\lambda$ is small enough to satisfy this upper-bound threshold, doubly exponential collapse still occurs, whereas large $\lambda$ vacates the upper bound.

2. **Residual skip connections (Claim 3.1).** For an attention network equipped with residual skip connections $X^{(\ell)} = X^{(\ell-1)} + \mathrm{SAN}_\ell(X^{(\ell-1)})$, there exist infinitely many parameterizations (for example, $W_V = 0$, or choices making the self-attention update orthogonal to the input representation) for which the depth-$L$ residual satisfies $\|R_L\|_{1,\infty} \ge \|R_0\|_{1,\infty}$ (where $R_\ell = \operatorname{res}(X^{(\ell)})$) for all $L \ge 1$.

## Depends on

- [Rank-one residual norm for token representations](attention-rank-one-residual-measure.md)
- [Doubly exponential rank collapse in pure self-attention](doubly-exponential-rank-collapse-pure-attention.md)

## Proof depends on

- [Rank-one residual norm for token representations](attention-rank-one-residual-measure.md)
- [Doubly exponential rank collapse in pure self-attention](doubly-exponential-rank-collapse-pure-attention.md)

## Sources

- Y. Dong, J.-B. Cordonnier, and A. Loukas, *Attention is not all you need: pure attention loses rank doubly exponentially with depth*, Proceedings of the 38th International Conference on Machine Learning (ICML 2021), PMLR 139, 2793–2803, Claim 3.1 and Corollary 3.2. <https://proceedings.mlr.press/v139/dong21a.html>
