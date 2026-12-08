# Soundness and closed-form dual-norm bounds of CROWN

CROWN linear propagation produces sound global affine bounds over any $\ell_p$-ball $\mathcal{B}_p(x_0, \varepsilon)$ and admits closed-form dual-norm extremization.

Let $f : \mathbb{R}^{d_0} \to \mathbb{R}^{d_L}$ be an $L$-layer feedforward network, let $p \in [1, \infty]$ with Hölder conjugate $q \in [1, \infty]$ ($1/p + 1/q = 1$), let $\mathcal{B}_p(x_0, \varepsilon) = \{x \in \mathbb{R}^{d_0} : \|x - x_0\|_p \le \varepsilon\}$ ($\varepsilon \ge 0$), and let $(\underline{A}^{(0)}, \underline{d}^{(0)})$ and $(\overline{A}^{(0)}, \overline{d}^{(0)})$ be the global linear lower and upper bounds produced by CROWN for an output vector $c \in \mathbb{R}^{d_L}$ using sound intermediate pre-activation bounds $[l^{(\ell)}, u^{(\ell)}]$.

Then (Zhang et al., NeurIPS 2018, Theorem 3.2 and Corollary 3.3):

1. **Soundness.** For every $x \in \mathcal{B}_p(x_0, \varepsilon)$, $\underline{A}^{(0)} x + \underline{d}^{(0)} \le c^\top f(x) \le \overline{A}^{(0)} x + \overline{d}^{(0)}$.


2. **Closed-form $\ell_p$-ball certification.** Minimizing the lower linear bound and maximizing the upper linear bound over $\mathcal{B}_p(x_0, \varepsilon)$ by Hölder's inequality yields

$$
\underline{A}^{(0)} x_0 + \underline{d}^{(0)} - \varepsilon \|\underline{A}^{(0)}\|_q \le c^\top f(x) \le \overline{A}^{(0)} x_0 + \overline{d}^{(0)} + \varepsilon \|\overline{A}^{(0)}\|_q \qquad \forall x \in \mathcal{B}_p(x_0, \varepsilon).
$$

## Depends on

- [CROWN linear relaxation and backward bound propagation](crown-linear-bounding-propagation.md)

## Proof depends on

- [CROWN linear relaxation and backward bound propagation](crown-linear-bounding-propagation.md)

## Sources

- H. Zhang, T.-W. Weng, P.-Y. Chen, C.-J. Hsieh, and L. Daniel, *Efficient neural network robustness certification with general activation functions*, Advances in Neural Information Processing Systems 31 (NeurIPS 2018), 4939–4948, Theorem 3.2 and Corollary 3.3. <https://proceedings.neurips.cc/paper_files/paper/2018/hash/d04863f100d59b3eb688a11f95b0ae60-Abstract.html>
