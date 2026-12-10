# NP-hardness of computing exact Lipschitz constants of ReLU networks

Computing the exact Euclidean ($\ell_2$) Lipschitz constant of a two-layer feedforward ReLU neural network is NP-hard, justifying tractable convex relaxations such as LipSDP.

Consider the decision problem **LIP-CST**: given matrices $W_1 \in \mathbb{Q}^{d_1 \times d_0}$ and $W_2 \in \mathbb{Q}^{d_2 \times d_1}$ and a constant $\ell \in \mathbb{Q}_{\ge 0}$, with $f(x) = W_2 \operatorname{ReLU}(W_1 x)$, decide whether $\operatorname{Lip}_2(f) = \sup_{x \ne y} \|f(x) - f(y)\|_2 / \|x - y\|_2 \le \ell$. (The page assumes rational entries; the source states real matrices.)

Then **LIP-CST is NP-hard** (Scaman and Virmaux, NeurIPS 2018, Problem 1 and Theorem 2).

**Proof outline.** For a scalar-output two-layer ReLU network with $b_1 = 0$, the gradient at a generic point $x$ has the form $W_1^\top \operatorname{diag}(s) W_2^\top$ for an activation pattern $s \in \{0, 1\}^{d_1}$ (and when $d_0 \ge d_1$ with $W_1$ of full row rank, every pattern $s \in \{0, 1\}^{d_1}$ is realized on an open cone). Reducing from computing the $\ell_\infty \to \ell_1$ operator norm (equivalently Max-Cut / quadratic maximization over $\{\pm 1\}^n$) encodes $\max_{s \in \{0, 1\}^{d_1}} \|W_1^\top \operatorname{diag}(s) W_2^\top\|_2$ into $\operatorname{Lip}_2(f)$.

## Depends on

- [Layerwise spectral-norm product bound on neural-network Lipschitz constant](spectral-product-lipschitz-upper-bound.md)

## Proof depends on

- [Layerwise spectral-norm product bound on neural-network Lipschitz constant](spectral-product-lipschitz-upper-bound.md)

## Sources

- A. Virmaux and K. Scaman, *Lipschitz regularity of deep neural networks: analysis and efficient estimation*, Advances in Neural Information Processing Systems 31 (NeurIPS 2018), 3839–3848, Theorem 2. <https://proceedings.neurips.cc/paper/2018/hash/d54e99a6c03704e95e6965532dec148b-Abstract.html>
