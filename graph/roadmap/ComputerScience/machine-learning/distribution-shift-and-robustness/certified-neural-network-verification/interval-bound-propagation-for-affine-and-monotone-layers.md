# Interval bound propagation for feedforward neural networks

Interval bound propagation (IBP) specifies the endpoints of an axis-aligned box at each layer. For the enclosure theorem, see [Soundness of interval bound propagation](ibp-soundness-and-wrapping-overapproximation.md).

Let $f : \mathbb{R}^{d_0} \to \mathbb{R}^{d_L}$ be an $L$-layer feedforward network with affine maps $z^{(\ell)} = W_\ell x^{(\ell-1)} + b_\ell$ and nondecreasing coordinatewise activation $\phi : \mathbb{R} \to \mathbb{R}$ ($x^{(\ell)} = \phi(z^{(\ell)})$ for $1 \le \ell \le L - 1$). Given an initial box $B^{(0)} = [l^{(0)}, u^{(0)}] = \{x \in \mathbb{R}^{d_0} : l^{(0)}_j \le x_j \le u^{(0)}_j \text{ for all } j\}$ with $l^{(0)} \le u^{(0)}$ (for instance $l^{(0)} = x_0 - \varepsilon \mathbf{1}$, $u^{(0)} = x_0 + \varepsilon \mathbf{1}$ for an $\ell_\infty$ ball of radius $\varepsilon \ge 0$), write $W_\ell^+ = \max(W_\ell, 0)$ and $W_\ell^- = \min(W_\ell, 0)$ entrywise, or equivalently midpoint $\mu^{(\ell-1)} = \frac{1}{2}(u^{(\ell-1)} + l^{(\ell-1)})$ and half-width $r^{(\ell-1)} = \frac{1}{2}(u^{(\ell-1)} - l^{(\ell-1)}) \ge 0$.

**Interval bound propagation (IBP)** recursively defines pre-activation bounds $[\underline{z}^{(\ell)}, \overline{z}^{(\ell)}]$ and post-activation bounds $[l^{(\ell)}, u^{(\ell)}]$ by

$$
\underline{z}^{(\ell)} = W_\ell^+ l^{(\ell-1)} + W_\ell^- u^{(\ell-1)} + b_\ell = W_\ell \mu^{(\ell-1)} + b_\ell - |W_\ell|\, r^{(\ell-1)},
$$

$$
\overline{z}^{(\ell)} = W_\ell^+ u^{(\ell-1)} + W_\ell^- l^{(\ell-1)} + b_\ell = W_\ell \mu^{(\ell-1)} + b_\ell + |W_\ell|\, r^{(\ell-1)},
$$

and $l^{(\ell)}=\phi(\underline z^{(\ell)})$, $u^{(\ell)}=\phi(\overline z^{(\ell)})$ for $1\le\ell\lt L$. At the final affine layer, if $L\ge1$, set $l^{(L)}=\underline z^{(L)}$ and $u^{(L)}=\overline z^{(L)}$ without applying $\phi$. If $L=0$, only the input box remains.

## Expansion

Statement prerequisites:

- [Feedforward network](../../supervised-learning/backpropagation/net.md)

## Sources

- S. Gowal, K. Dvijotham, R. Stanforth, R. Bunel, C. Qin, J. Uesato, R. Arandjelovic, T. Mann, and P. Kohli, *Scalable verified training for provably robust image classification*, Proceedings of the IEEE/CVF International Conference on Computer Vision (ICCV 2019), 4842–4851, Section 3. <https://doi.org/10.1109/ICCV.2019.00494>
- M. Mirman, T. Gehr, and M. Vechev, *Differentiable abstract interpretation for provably robust neural networks*, Proceedings of the 35th International Conference on Machine Learning (ICML 2018), PMLR 80, 3578–3586, Section 3. <https://proceedings.mlr.press/v80/mirman18b.html>
