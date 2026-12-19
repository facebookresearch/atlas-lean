# Multi-head self-attention over real vectors

Let $X\in\mathbb R^{n\times d}$ have one row per position, with $n,d\ge 1$. For $h\ge 1$ heads and positive key and value widths $d_k,d_v$, choose projections $W_b^Q,W_b^K\in\mathbb R^{d\times d_k}$ and $W_b^V\in\mathbb R^{d\times d_v}$ for $1\le b\le h$. Each head uses full-row scaled dot-product attention:

$$
H_b=\operatorname{softmax}\left(\frac{(XW_b^Q)(XW_b^K)^{\mathsf T}}{\sqrt{d_k}}\right)XW_b^V.
$$

Softmax acts separately on each row, including every position even when scores tie. With output projection $W^O\in\mathbb R^{h d_v\times d}$, **multi-head self-attention** concatenates the columns of the head outputs and projects back to width $d$:

$$
\operatorname{MultiHead}(X,X,X)=[H_1\mid\cdots\mid H_h]W^O.
$$

## Depends on

- [Softmax](../attention-and-low-rank-adaptation/softmax-attention-basics/softmax.md)
- [Single-head scaled dot-product attention](../attention-and-low-rank-adaptation/softmax-attention-basics/attn.md)

## Proof depends on

None.

## Sources

- A. Vaswani et al., [*Attention Is All You Need*](https://proceedings.neurips.cc/paper_files/paper/2017/file/3f5ee243547dee91fbd053c1c4a845aa-Paper.pdf), Advances in Neural Information Processing Systems 30 (2017), §§3.2.1–3.2.3, equation (1), the multi-head formula and encoder self-attention, pp. 3–5.
