# Benign overfitting of two-layer leaky-ReLU classifiers on noisy linear data

Gradient descent on a two-layer network with a smooth leaky activation fits noisy labels perfectly in high dimension, yet its test error stays near the label-noise rate: the overfitting is benign.

**Theorem (benign overfitting of two-layer leaky networks).** Let $\mu \in \mathbb{R}^p$. A clean sample is $(\tilde x, \tilde y)$ with $\tilde y$ uniform on $\{\pm 1\}$ and $\tilde x = \tilde y \mu + z$, where $z \sim P_{\mathrm{clust}}$ is a product distribution on $\mathbb{R}^p$ whose coordinates are mean zero with sub-Gaussian norm at most one, $P_{\mathrm{clust}}$ is $\lambda$-strongly log-concave for some $\lambda > 0$, and $\mathbb{E}\|z\|^2 \ge \kappa p$ for some $\kappa > 0$. Observed samples $(x, y)$ have $x = \tilde x$ and label $y = \tilde y$ with probability $1 - \eta(x)$ and $y = -\tilde y$ otherwise, where $\mathbb{E}\,\eta(x) \le \eta$. Train $f(x; W) = \sum_{j=1}^m a_j \phi(\langle w_j, x \rangle)$ with fixed $a_j$ uniform on $\{\pm 1/\sqrt m\}$ and an activation with $\phi(0) = 0$, $0 < \gamma \le \phi' \le 1$ and $|\phi''| \le H$, by full-batch gradient descent with step size $\alpha > 0$ on the empirical logistic loss $\hat L$ of $n$ observed samples, from $[W^{(0)}]_{ij} \sim N(0, \omega_{\mathrm{init}}^2)$. Fix $\delta \in (0, \tfrac12)$. There is a constant $C > 1$, depending on $\kappa$, $\gamma$ and $H$ but not on $n, p, m, \mu, \eta, \delta$, such that if

$$
n \ge C \log\frac1\delta, \quad p \ge C \max\Bigl\{ n \|\mu\|^2, \, n^2 \log\frac{n}{\delta} \Bigr\}, \quad \|\mu\|^2 \ge C \log\frac{n}{\delta}, \quad \eta \le \frac1C,
$$

$\alpha \le \bigl( C \max\{1, H/\sqrt m\} p^2 \bigr)^{-1}$ and $\omega_{\mathrm{init}} \sqrt{m p} \le \alpha$, then for every $0 < \varepsilon < 1/(2n)$ and every $T \ge C \hat L(W^{(0)}) / (\|\mu\|^2 \alpha \varepsilon^2)$, with probability at least $1 - 2\delta$ over the sample and the initialization, $y_i = \operatorname{sign} f(x_i; W^{(T)})$ for every training sample, including those with $y_i \ne \tilde y_i$, $\hat L(W^{(T)}) \le \varepsilon$, and

$$
\Pr\bigl( y \ne \operatorname{sign} f(x; W^{(T)}) \bigr) \le \eta + 2 \exp\Bigl( - \frac{n \|\mu\|^4}{C p} \Bigr),
$$

where $(x, y)$ is a fresh observed sample.

## Expansion

The proof tracks the signal component $\langle w_j, \mu \rangle$ and the noise components through the gradient-descent iterations, showing that the ratio of the losses of any two training examples stays bounded (a loss-ratio invariant) while the signal component grows linearly in the number of clean examples. Interpolation of the flipped labels uses the near-orthogonality of the noise vectors $z_i$ in dimension $p \gg n^2$, which needs $\mathbb{E}\|z\|^2 \ge \kappa p$. The test error follows from concentration of Lipschitz functions under the strongly log-concave law $P_{\mathrm{clust}}$, applied to $z \mapsto f(\pm\mu + z; W)$. Pages needed: near-orthogonality of high-dimensional samples, the loss-ratio invariant along gradient descent, the signal growth lemma, and Lipschitz concentration for strongly log-concave measures.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Frei, N. S. Chatterji and P. L. Bartlett, *Benign overfitting without linearity: neural network classifiers trained by gradient descent for noisy linear data*, Proceedings of the 35th Conference on Learning Theory (COLT 2022), PMLR 178, 2668-2703, 2022; numbering of arXiv:2202.05928v5, Theorem 3.1, with the data model of Section 2 and assumptions (A1)-(A6). <https://arxiv.org/abs/2202.05928v5>
