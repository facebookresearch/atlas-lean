# Continuous-time spherical self-attention ODE

Continuous-time layer-normalized self-attention evolves $n \ge 2$ unit tokens on the sphere $\mathbb{S}^{d-1}$ through an interacting-particle ODE driven by softmax weights and tangent-space projection.

Let $d \ge 2$ and $n \ge 2$ be integers, let $\beta \ge 0$ be an inverse temperature, and let $Q, K, V \in \mathbb{R}^{d \times d}$ be query, key, and value matrices (the identity-parameter case takes $Q = K = V = I_d$). For each unit vector $x \in \mathbb{S}^{d-1} = \{z \in \mathbb{R}^d : \|z\|_2 = 1\}$, let $\mathbf{P}_{x^\perp}(y) = y - \langle x, y \rangle x$ denote the orthogonal projection of $y \in \mathbb{R}^d$ onto the tangent space $T_x \mathbb{S}^{d-1}$.

Given token positions $x = (x_1, \dots, x_n) \in (\mathbb{S}^{d-1})^n$, define the attention weights

$$
A_{ij}(x) = \frac{e^{\beta \langle Q x_i, K x_j \rangle}}{Z_{\beta, i}(x)}, \qquad Z_{\beta, i}(x) = \sum_{k=1}^{n} e^{\beta \langle Q x_i, K x_k \rangle}.
$$

Since each exponential term is strictly positive and $n \ge 2$, the denominator satisfies $Z_{\beta, i}(x) \ge n e^{-\beta \|Q\|_2 \|K\|_2} > 0$ on $(\mathbb{S}^{d-1})^n$.

The **continuous-time self-attention (SA) ODE** on $(\mathbb{S}^{d-1})^n$ is

$$
\dot{x}_i(t) = \mathbf{P}_{x_i(t)^\perp}\!\left(\sum_{j=1}^{n} A_{ij}(x(t))\, V x_j(t)\right), \qquad i \in \{1, \dots, n\}.
$$

Replacing the row normalizer $Z_{\beta, i}(x)$ by the constant $n$ yields the **unnormalized self-attention (USA) ODE**:

$$
\dot{x}_i(t) = \mathbf{P}_{x_i(t)^\perp}\!\left(\frac{1}{n} \sum_{j=1}^{n} e^{\beta \langle Q x_i(t), K x_j(t) \rangle}\, V x_j(t)\right), \qquad i \in \{1, \dots, n\}.
$$

## Depends on

- [Softmax](../softmax-attention-basics/softmax.md)
- [Single-head scaled dot-product attention](../softmax-attention-basics/attn.md)

## Proof depends on

- [Softmax](../softmax-attention-basics/softmax.md)
- [Single-head scaled dot-product attention](../softmax-attention-basics/attn.md)

## Sources

- B. Geshkovski, C. Letrouit, Y. Polyanskiy, and P. Rigollet, *A mathematical perspective on transformers*, Bulletin of the American Mathematical Society 62(3) (2025), 427–479, Section 2.1 (SA and USA systems on the unit sphere). <https://doi.org/10.1090/bull/1863>
- B. Geshkovski, C. Letrouit, Y. Polyanskiy, and P. Rigollet, *The emergence of clusters in self-attention dynamics*, Advances in Neural Information Processing Systems 36 (NeurIPS 2023), Section 2. <https://proceedings.neurips.cc/paper_files/paper/2023/hash/b2b3e1d9840eba17ad9bbf073e009afe-Abstract-Conference.html>
