# Doubly exponential rank collapse in pure self-attention

In a depth-$L$ pure multi-head self-attention network without skip connections or MLPs, whenever the initial rank-one residual is small ($4\beta H d_k^{-1/2} \|\operatorname{res}(X^{(0)})\|_{1,\infty}^2 < 1$), the residual $\|\operatorname{res}(X^{(L)})\|_{1,\infty}$ decays doubly exponentially with depth $L$.

Consider a depth-$L$ ($L \ge 1$) pure multi-head self-attention network (without residual connections, layer normalization, or position-wise MLPs) with $H \ge 1$ heads per layer, key dimension $d_k \ge 1$, and layer maps

$$
X^{(\ell)} = \sum_{h=1}^{H} \operatorname{softmax}\!\left(\frac{X^{(\ell-1)} W_{QK}^{(\ell, h)} (X^{(\ell-1)})^\top}{\sqrt{d_k}}\right) X^{(\ell-1)} W_V^{(\ell, h)}, \qquad \ell = 1, \dots, L.
$$

Suppose there exists $\beta > 0$ such that the product of head weight norms satisfies $\|W_{QK}^{(\ell, h)}\|_1 \|W_V^{(\ell, h)}\|_{1, \infty} \le \beta$ for every layer $\ell \in \{1, \dots, L\}$ and head $h \in \{1, \dots, H\}$ (where $\|M\|_{1, \infty} = \sqrt{\|M\|_1 \|M\|_\infty}$).

Then the rank-one residual of the depth-$L$ representation satisfies (Dong, Cordonnier, and Loukas, Theorem 2.3):

$$
\|\operatorname{res}(X^{(L)})\|_{1, \infty} \le \left(\frac{4 \beta H}{\sqrt{d_k}}\right)^{\frac{3^L - 1}{2}} \|\operatorname{res}(X^{(0)})\|_{1, \infty}^{3^L}.
$$

In particular, whenever $4 \beta H d_k^{-1/2} \|R_0\|_{1, \infty}^2 < 1$ (with $R_0 = \operatorname{res}(X^{(0)})$), the distance $\|\operatorname{res}(X^{(L)})\|_{1, \infty}$ from $X^{(L)}$ to the set of matrices with identical rows decays **doubly exponentially** with depth $L$, at rate $\exp(-c \cdot 3^L)$; this does not by itself give a limit for the common row. Each attention layer contributes a cubic power $3$ because one factor comes from $\operatorname{res}(X^{(\ell-1)})$ in the value term and two factors come from bounding the row variation of the bilinear score matrix $X^{(\ell-1)} W_{QK} (X^{(\ell-1)})^\top$.

## Depends on

- [Single-head scaled dot-product attention](../softmax-attention-basics/attn.md)
- [Softmax weights sum to one](../softmax-attention-basics/sum-softmax.md)
- [Rank-one residual of token representations](attention-rank-one-residual-measure.md)

## Proof depends on

- [Single-head scaled dot-product attention](../softmax-attention-basics/attn.md)
- [Softmax weights sum to one](../softmax-attention-basics/sum-softmax.md)
- [Attention outputs lie in the convex hull of the values](../softmax-attention-basics/attn-mem-convex-hull.md)
- [Rank-one residual of token representations](attention-rank-one-residual-measure.md)

## Sources

- Y. Dong, J.-B. Cordonnier, and A. Loukas, *Attention is not all you need: pure attention loses rank doubly exponentially with depth*, Proceedings of the 38th International Conference on Machine Learning (ICML 2021), PMLR 139, 2793–2803, Theorem 2.3. <https://proceedings.mlr.press/v139/dong21a.html>
