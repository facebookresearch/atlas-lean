# Overcomplete sparse dictionary and sparse autoencoder model

An overcomplete sparse dictionary represents activations $x \in \mathbb{R}^d$ as sparse linear combinations $x = Dz$ of $m > d$ unit feature atoms, and a sparse autoencoder estimates $z$ via a single-layer encoder and $\ell_1$-penalized reconstruction.

Let $d \ge 1$ and $m > d$ be integers, and let $s \in \{1, \dots, d\}$.

1. **Overcomplete sparse generative model.** A **unit-norm dictionary** is a matrix $D = [d_1, \dots, d_m] \in \mathbb{R}^{d \times m}$ with $\|d_j\|_2 = 1$ for all $j$. A representation vector $x \in \mathbb{R}^d$ is generated in **$s$-sparse superposition** with noise $\xi \in \mathbb{R}^d$ if $x = D z + \xi$ for a latent feature vector $z \in \mathbb{R}^m$ (often $z \in \mathbb{R}_{\ge 0}^m$) with $\|z\|_0 = |\{j : z_j \ne 0\}| \le s$.
2. **Sparse autoencoder (SAE).** A **ReLU sparse autoencoder** of hidden width $m$ consists of an encoder matrix $W_{\mathrm{enc}} \in \mathbb{R}^{m \times d}$, an encoder bias $b_{\mathrm{enc}} \in \mathbb{R}^m$, a unit-column decoder dictionary $\hat{D} \in \mathbb{R}^{d \times m}$, and a decoder bias $b_{\mathrm{dec}} \in \mathbb{R}^d$, defining the latent code and reconstruction

$$
h(x) = \operatorname{ReLU}\!\bigl(W_{\mathrm{enc}}(x - b_{\mathrm{dec}}) + b_{\mathrm{enc}}\bigr), \qquad \hat{x}(x) = \hat{D}\, h(x) + b_{\mathrm{dec}},
$$

trained with sparsity penalty $\lambda > 0$ via the objective $\mathbb{E}[\|x - \hat{x}(x)\|_2^2 + \lambda \|h(x)\|_1]$ (with $\operatorname{ReLU}(u)_j = \max(u_j, 0)$).

## Depends on

- [Mutual coherence of a unit-norm dictionary or frame](mutual-coherence-of-a-unit-norm-frame.md)
- [Feedforward network](../../supervised-learning/backpropagation/net.md)

## Proof depends on

- [Mutual coherence of a unit-norm dictionary or frame](mutual-coherence-of-a-unit-norm-frame.md)
- [Feedforward network](../../supervised-learning/backpropagation/net.md)

## Sources

- B. A. Olshausen and D. J. Field, *Sparse coding with an overcomplete basis set: a strategy employed by V1?*, Vision Research 37(23) (1997), 3311–3325, Section 2. <https://doi.org/10.1016/S0042-6989(97)00169-7>
- R. Huben, H. Cunningham, L. R. Smith, A. Ewart, and L. Sharkey, *Sparse autoencoders find highly interpretable features in language models*, Proceedings of the 12th International Conference on Learning Representations (ICLR 2024), Section 2. <https://proceedings.iclr.cc/paper_files/paper/2024/hash/1fa1ab11f4bd5f94b2ec20e794dbfa3b-Abstract-Conference.html>
