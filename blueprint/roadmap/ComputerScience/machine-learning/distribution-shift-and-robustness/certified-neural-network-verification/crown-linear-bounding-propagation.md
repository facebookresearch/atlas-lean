# CROWN linear relaxation and backward bound propagation

CROWN encloses each nonlinear activation on $[l, u]$ between two affine functions and propagates linear lower and upper bounds backward through every layer by splitting coefficient matrices into positive and negative parts.

Let $f : \mathbb{R}^{d_0} \to \mathbb{R}^{d_L}$ be an $L$-layer feedforward network with pre-activation bounds $l^{(\ell)}_i \le z^{(\ell)}_i(x) \le u^{(\ell)}_i$ valid over an input perturbation region $\mathcal{B}$ (such as an $\ell_p$-ball $\mathcal{B}_p(x_0, \varepsilon)$) for all hidden layers $1 \le \ell \le L - 1$ and neurons $i \in \{1, \dots, d_\ell\}$.

1. **Neuron-wise affine bounds.** For each hidden neuron $(\ell, i)$, choose affine bounding parameters $(\underline{\alpha}^{(\ell)}_i, \underline{\beta}^{(\ell)}_i)$ and $(\overline{\alpha}^{(\ell)}_i, \overline{\beta}^{(\ell)}_i)$ such that

$$
\underline{\alpha}^{(\ell)}_i z + \underline{\beta}^{(\ell)}_i \le \phi(z) \le \overline{\alpha}^{(\ell)}_i z + \overline{\beta}^{(\ell)}_i \qquad \text{for all } z \in [l^{(\ell)}_i, u^{(\ell)}_i].
$$

For an unstable ReLU neuron ($l < 0 < u$), CROWN takes the triangle upper chord $\overline{\alpha} = \frac{u}{u - l}$, $\overline{\beta} = -\frac{u l}{u - l}$, and any lower slope $\underline{\alpha} \in [0, 1]$ with $\underline{\beta} = 0$ (such as $\underline{\alpha} = \mathbf{1}_{u > -l}$, minimizing triangle area).

2. **Backward linear propagation.** Starting from an output linear functional $c^\top f(x) = \underline{A}^{(L)} z^{(L)} + \underline{d}^{(L)}$ with $\underline{A}^{(L)} = c^\top$ and $\underline{d}^{(L)} = 0$, backward substitution at layer $\ell$ splits $\underline{A}^{(\ell)} = (\underline{A}^{(\ell)})^+ + (\underline{A}^{(\ell)})^-$ into nonnegative and nonpositive entries, replaces positive coefficients by the lower affine relaxation and negative coefficients by the upper affine relaxation, and composes with $z^{(\ell)} = W_\ell x^{(\ell-1)} + b_\ell$, producing global affine bounds $\underline{A}^{(0)} x + \underline{d}^{(0)} \le c^\top f(x) \le \overline{A}^{(0)} x + \overline{d}^{(0)}$ on $\mathcal{B}$.

## Depends on

- [Triangle convex-hull relaxation of an unstable ReLU neuron](relu-triangle-convex-hull-relaxation.md)

## Proof depends on

- [Triangle convex-hull relaxation of an unstable ReLU neuron](relu-triangle-convex-hull-relaxation.md)

## Sources

- H. Zhang, T.-W. Weng, P.-Y. Chen, C.-J. Hsieh, and L. Daniel, *Efficient neural network robustness certification with general activation functions*, Advances in Neural Information Processing Systems 31 (NeurIPS 2018), 4939–4948, Section 3 and Theorem 3.2. <https://proceedings.neurips.cc/paper_files/paper/2018/hash/d04863f100d59b3eb688a11f95b0ae60-Abstract.html>
- G. Singh, T. Gehr, M. Püschel, and M. Vechev, *An abstract domain for certifying neural networks*, Proceedings of the ACM on Programming Languages 3(POPL) (2019), Article 41, Section 3. <https://doi.org/10.1145/3290354>
