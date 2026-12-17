# Strong convergence of the iterative soft-thresholding algorithm (ISTA)

For $\ell^1$-regularized linear inverse problems in $\ell^2(\mathbb{N})$ with step size $0 < \tau < 1 / \|K\|^2$, the iterative soft-thresholding algorithm converges strongly in $\ell^2(\mathbb{N})$ to a global minimizer of the variational functional.

**Theorem (Daubechies–Defrise–De Mol, 2004).** Let $Y$ be a real Hilbert space, let $K : \ell^2(\mathbb{N}) \to Y$ be a nonzero bounded linear operator, let $w = (w_i)_{i \in \mathbb{N}}$ satisfy $w_i \ge c > 0$, and let $y^\delta \in Y$. Choose a step size $\tau \in (0, 1 / \|K\|^2)$ (equivalently, rescale so $\|K\| < 1$ and $\tau = 1$). Starting from any $x^{(0)} \in \ell^2(\mathbb{N})$, define the **ISTA iterates** by

$$
x^{(k+1)} := S_{\tau w / 2}\!\left(x^{(k)} + \tau K^*\bigl(y^\delta - K x^{(k)}\bigr)\right) \qquad (k = 0, 1, 2, \dots),
$$

where $S_{\tau w / 2}$ is the [soft-thresholding operator](soft-thresholding-proximal-operator.md). Then the sequence $(x^{(k)})_{k \ge 0}$ converges **strongly** in $\ell^2(\mathbb{N})$ to a global minimizer $x^* \in \ell^2(\mathbb{N})$ of $\Phi_{w, 1}(x; y^\delta) = \|K x - y^\delta\|_Y^2 + \sum_i w_i |x_i|$ (which is unique if $K$ is injective).

**Proof sketch.** Introduce the surrogate functional $\Phi^{\mathrm{sur}}(x; a) := \Phi_{w, 1}(x; y^\delta) + \tau^{-1}\|x - a\|_{\ell^2}^2 - \|K(x - a)\|_Y^2$. Because $\tau \|K\|^2 < 1$, $\Phi^{\mathrm{sur}}(\cdot; x^{(k)})$ strictly majorizes $\Phi_{w, 1}$ and is minimized uniquely by $x^{(k+1)}$. This yields monotone objective descent, $\sum_{k=0}^\infty \|x^{(k+1)} - x^{(k)}\|_{\ell^2}^2 < \infty$, boundedness of $(x^{(k)})$, and weak convergence via [Opial's property](../../hilbert-spaces/weak-convergence/opial-property/opial-liminf.md) to a fixed point $x^*$ of $T(x) = S_{\tau w/2}(x + \tau K^*(y^\delta - K x))$ (a global minimizer by Fermat's rule). Because the thresholded tail coordinates vanish uniformly on $\ell^2$ neighborhoods via $w_i \ge c > 0$, weak convergence upgrades to strong $\ell^2$-convergence.

## Depends on

- [Sparsity-promoting $\ell^p$ variational regularization on sequence spaces](l1-sparse-regularization-variational-model.md)
- [Soft-thresholding as the proximal operator of the $\ell^1$ norm](soft-thresholding-proximal-operator.md)

## Proof depends on

- [Sparsity-promoting $\ell^p$ variational regularization on sequence spaces](l1-sparse-regularization-variational-model.md)
- [Soft-thresholding as the proximal operator of the $\ell^1$ norm](soft-thresholding-proximal-operator.md)
- [Existence, stability, and convergence of Banach-space variational regularization](variational-tikhonov-existence-stability-convergence.md)
- [Opial's property](../../hilbert-spaces/weak-convergence/opial-property/opial-liminf.md)

## Sources

- I. Daubechies, M. Defrise, and C. De Mol, [*An iterative thresholding algorithm for linear inverse problems with a sparsity constraint*](https://doi.org/10.1002/cpa.20042), Comm. Pure Appl. Math. 57(11) (2004), 1413–1457: Section 3.
