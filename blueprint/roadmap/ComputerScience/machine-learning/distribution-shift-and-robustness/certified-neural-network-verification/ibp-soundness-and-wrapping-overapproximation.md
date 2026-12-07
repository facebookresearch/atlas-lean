# Soundness and wrapping overapproximation of interval bound propagation

Interval bound propagation soundly encloses the exact reachable set of every layer and is coordinatewise exact for a single affine map, but loses inter-coordinate correlations across composition, incurring exponential wrapping growth.

Let $f : \mathbb{R}^{d_0} \to \mathbb{R}^{d_L}$ be an $L$-layer feedforward network with nondecreasing coordinatewise activations $\phi$, and let $[l^{(\ell)}, u^{(\ell)}]$ and $[\underline{z}^{(\ell)}, \overline{z}^{(\ell)}]$ be produced by interval bound propagation from an input box $[l^{(0)}, u^{(0)}]$ ($l^{(0)} \le u^{(0)}$).

1. **Layerwise soundness.** For every $x \in [l^{(0)}, u^{(0)}]$ and every $\ell \in \{1, \dots, L\}$, $\underline{z}^{(\ell)} \le z^{(\ell)}(x) \le \overline{z}^{(\ell)}$ coordinatewise, and $l^{(\ell)} \le x^{(\ell)}(x) \le u^{(\ell)}$ for $1 \le \ell \le L - 1$.

2. **Single-layer coordinatewise exactness.** For $\ell = 1$ and each output coordinate $i$, $\overline{z}^{(1)}_i = \max_{x \in [l^{(0)}, u^{(0)}]} (W_1 x + b_1)_i$ and $\underline{z}^{(1)}_i = \min_{x \in [l^{(0)}, u^{(0)}]} (W_1 x + b_1)_i$.

3. **Multi-layer wrapping effect.** For $L \ge 2$ linear layers $W_2 W_1$ (with identity activation), IBP produces half-width $|W_2| |W_1| r^{(0)}$, which can strictly exceed the exact composed half-width $|W_2 W_1| r^{(0)}$; iterating a planar $45^\circ$ rotation $R_{\pi/4}$ for $k$ layers multiplies the IBP box radius by $(\sqrt{2})^k = 2^{k/2}$ even though $R_{\pi/4}^k$ is an isometry.

**Proof.** Soundness follows by induction on $\ell$: if $l^{(\ell-1)} \le x^{(\ell-1)} \le u^{(\ell-1)}$, then $W_\ell^+ l^{(\ell-1)} + W_\ell^- u^{(\ell-1)} \le W_\ell x^{(\ell-1)} \le W_\ell^+ u^{(\ell-1)} + W_\ell^- l^{(\ell-1)}$, and monotonicity of $\phi$ preserves inequalities. For $\ell = 1$, choosing $x_j = u^{(0)}_j$ when $(W_1)_{ij} \ge 0$ and $l^{(0)}_j$ otherwise attains $\overline{z}^{(1)}_i$. For $R_{\pi/4}$, every row of $|R_{\pi/4}|$ has entry sum $\sqrt{2}$, so $|R_{\pi/4}|^k \mathbf{1} = 2^{k/2} \mathbf{1}$.

## Depends on

- [Interval bound propagation for feedforward neural networks](interval-bound-propagation-for-affine-and-monotone-layers.md)

## Proof depends on

- [Interval bound propagation for feedforward neural networks](interval-bound-propagation-for-affine-and-monotone-layers.md)

## Sources

- M. Mirman, T. Gehr, and M. Vechev, *Differentiable abstract interpretation for provably robust neural networks*, Proceedings of the 35th International Conference on Machine Learning (ICML 2018), PMLR 80, 3578–3586, Section 3. <https://proceedings.mlr.press/v80/mirman18b.html>
- S. Gowal, K. Dvijotham, R. Stanforth, R. Bunel, C. Qin, J. Uesato, R. Arandjelovic, T. Mann, and P. Kohli, *Scalable verified training for provably robust image classification*, ICCV 2019, 4842–4851, Section 3. <https://doi.org/10.1109/ICCV.2019.00494>
