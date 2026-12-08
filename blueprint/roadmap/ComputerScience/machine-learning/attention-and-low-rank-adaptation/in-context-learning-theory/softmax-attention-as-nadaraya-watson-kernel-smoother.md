# Softmax self-attention as a Nadaraya–Watson kernel smoother

On query and key embeddings on the unit sphere, softmax attention coincides identically with the Nadaraya–Watson nonparametric kernel regression estimator using the Gaussian kernel $K(r) = e^{-r^2/h}$.

Let $n \ge 1$ and $d_k, d_v \ge 1$ be integers, let $\beta > 0$ be an inverse temperature (for standard scaled dot-product attention, $\beta = d_k^{-1/2}$), let a query $q$ and keys $k_1, \dots, k_n$ lie on the unit sphere $\mathbb{S}^{d_k - 1} \subset \mathbb{R}^{d_k}$, and let $v_1, \dots, v_n \in \mathbb{R}^{d_v}$ be value vectors.

Because

$$
-\frac{\beta}{2} \|q - k_j\|_2^2 = \beta \langle q, k_j \rangle - \beta,
$$

and the last term is independent of $j \in \{1, \dots, n\}$, shift invariance of the softmax normalizer yields the exact algebraic identity

$$
\sum_{j=1}^{n} \frac{e^{\beta \langle q, k_j \rangle}}{\sum_{m=1}^{n} e^{\beta \langle q, k_m \rangle}} v_j = \frac{\sum_{j=1}^{n} K(\|q - k_j\|_2) \, v_j}{\sum_{m=1}^{n} K(\|q - k_m\|_2)}, \qquad K(r) = e^{-r^2/h},
$$

with bandwidth $h = 2/\beta$. That is, softmax attention on the unit sphere is identically the **Nadaraya–Watson kernel smoother** with Gaussian kernel $K$. More generally, without equal key norms, softmax attention is a kernel smoother with the exponential kernel $K(q, k) = e^{\beta \langle q, k \rangle}$ (Tsai et al., 2019; used by Collins et al., 2024 to analyze in-context nonparametric regression).

## Expansion

Statement prerequisites:

- [Softmax](../softmax-attention-basics/softmax.md)
- [Single-head scaled dot-product attention](../softmax-attention-basics/attn.md)
- [Attention weights](../softmax-attention-basics/attention-weights.md)

Proof prerequisites:

- [Softmax](../softmax-attention-basics/softmax.md)
- [Single-head scaled dot-product attention](../softmax-attention-basics/attn.md)
- [Attention weights](../softmax-attention-basics/attention-weights.md)

## Sources

- Y.-H. H. Tsai, S. Bai, M. Yamada, L.-P. Morency, and R. Salakhutdinov, *Transformer dissection: an unified understanding for transformer's attention via the lens of kernel*, Proceedings of the 2019 Conference on Empirical Methods in Natural Language Processing (EMNLP-IJCNLP 2019), 4344–4353, Section 2. <https://aclanthology.org/D19-1443/>
- L. Collins, A. Parulekar, A. Mokhtari, S. Sanghavi, and S. Shakkottai, *In-context learning with transformers: softmax attention adapts to function Lipschitzness*, Advances in Neural Information Processing Systems 37 (NeurIPS 2024), Section 2 and Appendix B.1. <https://doi.org/10.52202/079017-2942>
