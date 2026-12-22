# Gradient diffeomorphism onto its image

Let $\Omega\subseteq\mathbb R^n$ be open and convex and let $f:\Omega\to\mathbb R$ be $C^2$. Assume the Hessian is positive definite at every point: $D^2f(z)[h,h]>0$ for $z\in\Omega$ and nonzero $h\in\mathbb R^n$. Use the Euclidean dot product to represent $Df(x)$ by the gradient $\nabla f(x)$. Set $\Omega^*=\{\nabla f(x):x\in\Omega\}$. The gradient is a $C^1$ diffeomorphism from $\Omega$ onto $\Omega^*$: the image is open and the inverse on this image is continuously differentiable.

## Depends on

- [Hessian matrix](../../../../real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Convex set](../../../../../Geometry/convex-geometry/convex-set.md)
- [The dot product with a fixed vector](../../../../real-functions/multivariable-calculus/gradient/dot-l.md)

## Proof depends on

- [Hessian entries as second Fréchet derivatives](../../../../real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix-eq-fderiv-fderiv.md): the derivative of the gradient is the Hessian. A nonzero kernel vector would have zero Hessian quadratic form, so this square matrix is invertible.
- [Inverse function theorem](../../../../calculus-in-normed-spaces/inverse-function-theorem.md): the gradient has a continuously differentiable inverse near every image point. These image neighborhoods show that the image is open.
- [Strict monotonicity of a gradient with positive-definite Hessian](strict-monotonicity-of-a-gradient-with-positive-definite-hessian.md): distinct points cannot have the same gradient. Each local inverse therefore agrees with the single inverse on its image neighborhood.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 13](https://www.math.ucdavis.edu/~hunter/book/ch13.pdf#page=41), §13.8, (13.73) and Lemma 13.41 and proof, pp. 417–418.
