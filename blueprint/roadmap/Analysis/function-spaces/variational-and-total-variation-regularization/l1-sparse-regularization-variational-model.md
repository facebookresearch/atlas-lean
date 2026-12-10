# Sparsity-promoting $\ell^p$ variational regularization on sequence spaces

Sparsity-promoting variational regularization on $\ell^2(\mathbb{N})$ minimizes the quadratic data misfit $\|K x - y^\delta\|_Y^2$ plus a weighted $\ell^p$ penalty $\sum_i w_i |x_i|^p$ ($1 \le p \le 2$), recovering sparse coefficients in an orthonormal basis or frame.

Let $Y$ be a real Hilbert space, let $K : \ell^2(\mathbb{N}) \to Y$ be a bounded linear operator, let $1 \le p \le 2$, and let $w = (w_i)_{i \in \mathbb{N}}$ be a sequence of real weights uniformly bounded away from zero ($w_i \ge c > 0$ for all $i$). For noisy data $y^\delta \in Y$, the **weighted $\ell^p$-regularized variational functional** is

$$
\Phi_{w, p}(x; y^\delta) := \|K x - y^\delta\|_Y^2 + \sum_{i \in \mathbb{N}} w_i |x_i|^p \qquad \bigl(x \in \ell^2(\mathbb{N})\bigr),
$$

with value $+\infty$ when $\sum_i w_i |x_i|^p = \infty$. Because $p \le 2$ and $w_i \ge c > 0$, the penalty $\mathcal{R}_{w, p}(x) := \sum_i w_i |x_i|^p$ satisfies $\|x\|_{\ell^2}^p \le \|x\|_{\ell^p}^p \le c^{-1} \mathcal{R}_{w, p}(x)$, so $\mathcal{R}_{w, p}$ is proper, convex, norm-coercive, and weakly sequentially lower semicontinuous on $\ell^2(\mathbb{N})$. At $p = 1$, Fermat's optimality condition $2 K^*(y^\delta - K x^*) \in \partial \mathcal{R}_{w, 1}(x^*)$ requires $|2(K^*(y^\delta - K x^*))_i| = w_i$ on every nonzero coordinate $x^*_i \ne 0$; because $K^*(y^\delta - K x^*) \in \ell^2(\mathbb{N})$ and $w_i \ge c > 0$, every minimizer $x^*$ has finite support.

## Depends on

- [Convex variational Tikhonov regularization in Banach spaces](variational-tikhonov-regularization-banach.md)

## Proof depends on

None.

## Sources

- I. Daubechies, M. Defrise, and C. De Mol, [*An iterative thresholding algorithm for linear inverse problems with a sparsity constraint*](https://doi.org/10.1002/cpa.20042), Comm. Pure Appl. Math. 57(11) (2004), 1413–1457: Section 1.
