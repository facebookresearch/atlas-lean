# Backprojection operator

The backprojection operator integrates a sinogram function over all projection angles passing through each planar point, serving as the formal dual transform to the planar Radon transform.

**Definition.** For a measurable function $g : \mathbb{R} \times [0, \pi) \to \mathbb{C}$ such that $\theta \mapsto g(x_1 \cos\theta + x_2 \sin\theta, \theta)$ is integrable on $[0, \pi)$ at $x = (x_1, x_2) \in \mathbb{R}^2$, the **planar backprojection operator** $R^*$ is defined by

$$(R^* g)(x_1, x_2) = \int_0^\pi g(x_1 \cos\theta + x_2 \sin\theta, \theta)\,d\theta.$$

When the integrand is not integrable at $x$, the value is left undefined (or assigned zero under a Bochner-integral convention).

## Remarks

In tomographic reconstruction, $R^*$ is the formal $L^2$-adjoint of the [planar Radon transform](../../../Analysis/harmonic-analysis/integral-transforms/radon-transform/radon.md) on $\mathbb{R} \times [0, \pi)$ with respect to Lebesgue measure $dp\,d\theta$.

## Depends on

- [Radon transform on the plane](../../../Analysis/harmonic-analysis/integral-transforms/radon-transform/radon.md)

## Proof depends on

None.

## Sources

- F. Natterer, *The Mathematics of Computerized Tomography*, SIAM Classics in Applied Mathematics 32 (2001), Chapter II (backprojection operator $R^{\#}$), <https://doi.org/10.1137/1.9780898719284>.
- C. L. Epstein, *Introduction to the Mathematics of Medical Imaging*, 2nd ed., SIAM (2008), Chapter 6 (backprojection operator), <https://doi.org/10.1137/1.9780898717792>.
