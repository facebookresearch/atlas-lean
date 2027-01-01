# Implicit bias of mirror descent on underdetermined problems

On an underdetermined linear regression, if mirror descent started at the minimizer of its potential converges to an interpolant, then its limit is the interpolant closest to that point in Bregman divergence.

**Theorem (implicit bias of mirror descent).** Let $X \in \mathbb{R}^{n \times d}$, $y \in \mathbb{R}^n$ with $\mathcal{G} = \{ w : X w = y \}$ nonempty, and let $L(w) = \sum_{i=1}^n \ell(\langle x_i, w \rangle, y_i)$ for a loss $\ell(\cdot, y)$ that is convex, differentiable and uniquely minimized at $y$. Let $\psi : \mathbb{R}^d \to \mathbb{R}$ be strictly convex and differentiable with Bregman divergence $D_\psi(w, w') = \psi(w) - \psi(w') - \langle \nabla \psi(w'), w - w' \rangle$, and consider mirror descent

$$
\nabla \psi(w_{t+1}) = \nabla \psi(w_t) - \eta_t \nabla L(w_t), \qquad w_0 = \operatorname*{arg\,min}_{w} \psi(w).
$$

Here $\psi$ is assumed to attain its minimum. Since $\psi$ is strictly convex, $\nabla \psi$ is injective, so $w_{t+1}$ is unique if it exists. It always exists if $\psi$ is strongly convex, for then $\nabla \psi$ maps onto $\mathbb{R}^d$. Strict convexity alone is not enough: for $\psi(w) = \sqrt{1 + w^2}$ on the line, $\nabla \psi$ takes its values in $(-1, 1)$ and $w_0 = 0$, and for $L(w) = \frac12 (w - 1)^2$ and $\eta_0 \ge 1$ the first update asks for $\nabla \psi(w_1) = \eta_0$, which is outside this range. If all iterates exist and the step sizes are such that they converge to a global minimizer $w_\infty$ of $L$ (so $w_\infty \in \mathcal{G}$), then

$$
w_\infty = \operatorname*{arg\,min}_{w \in \mathcal{G}} D_\psi(w, w_0) .
$$

In contrast, for steepest descent with respect to a general norm, the limit need not be the minimum-norm interpolant.

## Expansion

Every gradient of $L$ lies in the row space of $X$, so $\nabla \psi(w_t) - \nabla \psi(w_0)$ stays in that row space; at the limit this is exactly the first-order optimality condition of the Bregman projection of $w_0$ onto $\mathcal{G}$, whose solution is unique by strict convexity. Pages needed: Bregman divergence and its three-point identity, the KKT characterization of Bregman projection onto an affine set, and a counterexample for steepest descent in the $\ell_\infty$ norm.

## Depends on

- [A limit of SGD from zero that interpolates is the minimum-norm interpolant](../../supervised-learning/implicit-regularization-of-sgd-in-linear-models/norm-le-of-tendsto-sgd-iterate.md)
- [Bregman divergence (prox-function) of a distance-generating function](../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/mirror-descent/bregman.md)

## Proof depends on

- [A limit of SGD from zero that interpolates is the minimum-norm interpolant](../../supervised-learning/implicit-regularization-of-sgd-in-linear-models/norm-le-of-tendsto-sgd-iterate.md)
- [Bregman divergence (prox-function) of a distance-generating function](../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/mirror-descent/bregman.md)

## Sources

- S. Gunasekar, J. Lee, D. Soudry and N. Srebro, *Characterizing implicit bias in terms of optimization geometry*, Proceedings of the 35th International Conference on Machine Learning (ICML 2018), PMLR 80, 1832-1841, 2018; numbering of arXiv:1802.08246v3, Theorem 1. <https://arxiv.org/abs/1802.08246v3>
