# Softmax self-attention as a Nadaraya–Watson kernel smoother

On unit-norm query and key embeddings, scaled dot-product softmax attention coincides identically with the Nadaraya–Watson nonparametric kernel regression estimator using an isotropic Gaussian RBF kernel of bandwidth $\beta^{-1/2}$.

Let $n \ge 1$ and $d_k, d_v \ge 1$ be integers, let $\beta > 0$ be an inverse temperature (for standard scaled dot-product attention, $\beta = d_k^{-1/2}$), let keys $k_1, \dots, k_n \in \mathbb{R}^{d_k}$ satisfy $\|k_1\|_2 = \dots = \|k_n\|_2 = r$ for a common radius $r > 0$, let $q \in \mathbb{R}^{d_k}$ be any query vector, and let $v_1, \dots, v_n \in \mathbb{R}^{d_v}$ be value vectors.

Because

$$
-\frac{\beta}{2} \|q - k_j\|_2^2 = \beta \langle q, k_j \rangle - \frac{\beta}{2} \|q\|_2^2 - \frac{\beta}{2} r^2,
$$

and the last two terms are independent of $j \in \{1, \dots, n\}$, shift invariance of the softmax normalizer yields the exact algebraic identity

$$
\sum_{j=1}^{n} \frac{e^{\beta \langle q, k_j \rangle}}{\sum_{m=1}^{n} e^{\beta \langle q, k_m \rangle}} v_j = \frac{\sum_{j=1}^{n} K_h(q, k_j) \, v_j}{\sum_{m=1}^{n} K_h(q, k_m)}, \qquad K_h(q, k) = \exp\!\left(-\frac{\|q - k\|_2^2}{2 h^2}\right),
$$

with bandwidth $h = \beta^{-1/2}$. That is, softmax attention with equal-norm keys is identically the **Nadaraya–Watson kernel smoother** with Gaussian RBF kernel $K_h$. More generally, without equal key norms, softmax attention is a kernel smoother with the asymmetric exponential kernel $K(q, k) = e^{\beta \langle q, k \rangle}$ (Tsai et al., 2019; used by Collins et al., 2024 to analyze in-context nonparametric regression).

## Depends on

- [Softmax](../softmax-attention-basics/softmax.md)
- [Single-head scaled dot-product attention](../softmax-attention-basics/attn.md)
- [Attention weights](../softmax-attention-basics/attention-weights.md)

## Proof depends on

- [Softmax](../softmax-attention-basics/softmax.md)
- [Single-head scaled dot-product attention](../softmax-attention-basics/attn.md)
- [Attention weights](../softmax-attention-basics/attention-weights.md)

## Sources

- Y.-H. H. Tsai, S. Bai, M. Yamada, L.-P. Morency, and R. Salakhutdinov, *Transformer dissection: an unified understanding for transformer's attention via the lens of kernel*, Proceedings of the 2019 Conference on Empirical Methods in Natural Language Processing (EMNLP-IJCNLP 2019), 4344–4353, Section 2. <https://aclanthology.org/D19-1443/>
- L. Collins, A. Parulekar, A. Mokhtari, S. Sanghavi, and S. Shakkottai, *In-context learning with transformers: softmax attention adapts to function Lipschitzness*, Advances in Neural Information Processing Systems 37 (NeurIPS 2024), Section 2. <https://doi.org/10.52202/079017-2942>
