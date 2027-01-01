# Kernel and rich regimes of diagonal linear networks

Gradient flow on a diagonal linear network for underdetermined least squares from initialization scale alpha converges to the interpolant minimizing an explicit potential that interpolates between the l2 norm at large scale and the l1 norm at small scale.

**Theorem (kernel and rich regimes of diagonal linear networks).** Let $X \in \mathbb{R}^{n \times d}$ and $y \in \mathbb{R}^n$ with $\{ \beta : X\beta = y \}$ nonempty. Parameterize $\beta(w) = w_+^2 - w_-^2$ (coordinatewise squares) for $w = (w_+, w_-) \in \mathbb{R}^{2d}$ and run gradient flow on $\frac12 \|X \beta(w) - y\|^2$ from $w_+(0) = w_-(0) = \alpha \mathbf{1}$ with $\alpha > 0$. If the limit $\beta^\infty_\alpha$ of $\beta(w(t))$ exists and satisfies $X \beta^\infty_\alpha = y$, then

$$
\beta^\infty_\alpha = \operatorname*{arg\,min}_{\beta : X\beta = y} Q_\alpha(\beta), \qquad Q_\alpha(\beta) = \alpha^2 \sum_{i=1}^{d} q\Bigl( \frac{\beta_i}{\alpha^2} \Bigr), \qquad q(z) = 2 - \sqrt{4 + z^2} + z \operatorname{arcsinh}\frac{z}{2} ,
$$

and the minimizer is unique because $Q_\alpha$ is strictly convex. As $\alpha \to \infty$, $4\alpha^2 Q_\alpha(\beta) \to \|\beta\|_2^2$ and $\beta^\infty_\alpha$ tends to the minimum-$\ell^2$-norm interpolant. As $\alpha \to 0$, $Q_\alpha(\beta) / \ln(1/\alpha^2)$ tends to $\|\beta\|_1$, so every cluster point of $\beta^\infty_\alpha$ is a minimum-$\ell^1$-norm interpolant, and $\beta^\infty_\alpha$ converges to it when that interpolant is unique.

## Expansion

The proof guesses the potential from the dynamics: along the flow, $\nabla Q_\alpha(\beta(t))$ stays in the row space of $X$, because $\beta(t) = 2\alpha^2 \sinh\bigl( 4 X^\top \int_0^t (y - X\beta(s)) \, ds \bigr)$ coordinatewise, and the KKT conditions $X\beta = y$, $\nabla Q_\alpha(\beta) \in \operatorname{range} X^\top$ characterize the minimizer of a strictly convex function on an affine set. The two limits follow from the asymptotics $q(z) \sim z^2 / 4$ as $z \to 0$ and $q(z) \sim |z| \ln |z|$ as $|z| \to \infty$; when the $\ell^1$ minimizer is not unique, this shows only that cluster points are $\ell^1$ minimizers. For $X = (1, 1)$ and $y = 1$ the $\ell^1$ minimizers are the points $(s, 1 - s)$ with $0 \le s \le 1$, and by symmetry $\beta^\infty_\alpha = (\frac12, \frac12)$ at every scale $\alpha$. Pages needed: the hyperbolic-sine solution of the diagonal flow, the KKT characterization for strictly convex objectives on affine sets, and the asymptotics of $q$.

## Depends on

- [An interpolant in the span of the data has minimum norm](../../supervised-learning/implicit-regularization-of-sgd-in-linear-models/norm-le-of-mem-span-of-interpolates.md)

## Proof depends on

- [An interpolant in the span of the data has minimum norm](../../supervised-learning/implicit-regularization-of-sgd-in-linear-models/norm-le-of-mem-span-of-interpolates.md)

## Sources

- B. Woodworth, S. Gunasekar, J. D. Lee, E. Moroshko, P. Savarese, I. Golan, D. Soudry and N. Srebro, *Kernel and rich regimes in overparametrized models*, Proceedings of the 33rd Conference on Learning Theory (COLT 2020), PMLR 125, 3635-3673, 2020; numbering of arXiv:2002.09277v3, Theorem 1. <https://arxiv.org/abs/2002.09277v3>
