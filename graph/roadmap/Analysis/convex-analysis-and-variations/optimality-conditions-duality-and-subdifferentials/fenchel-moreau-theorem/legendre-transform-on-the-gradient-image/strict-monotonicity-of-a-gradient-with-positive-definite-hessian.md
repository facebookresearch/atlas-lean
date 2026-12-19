# Strict monotonicity of a gradient with positive-definite Hessian

Let $\Omega\subseteq\mathbb R^n$ be open and convex and let $f:\Omega\to\mathbb R$ be $C^2$. Assume the Hessian is positive definite at every point: $D^2f(z)[h,h]>0$ for $z\in\Omega$ and nonzero $h\in\mathbb R^n$. Use the Euclidean dot product to represent $Df(x)$ by the gradient $\nabla f(x)$. If $x,y\in\Omega$ and $x\ne y$, then

$$ (\nabla f(x)-\nabla f(y))\cdot(x-y)>0. $$

## Depends on

- [Hessian matrix](../../../../real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Convex set](../../../../../Geometry/convex-geometry/convex-set.md)
- [The dot product with a fixed vector](../../../../real-functions/multivariable-calculus/gradient/dot-l.md)

## Proof depends on

- [Hadamard's lemma](../../../../real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/taylor-s-theorem-in-several-variables/eq-add-segment-average-fderiv-apply-sub.md): integrate the derivative of the gradient on the segment from $y$ to $x$, which lies in $\Omega$ by convexity.
- [Hessian entries as second Fréchet derivatives](../../../../real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix-eq-fderiv-fderiv.md): taking the dot product with $h=x-y$ gives the integral of $D^2 f(y+th)[h,h]$ over $0\le t\le1$. This continuous integrand is positive throughout the segment.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 13](https://www.math.ucdavis.edu/~hunter/book/ch13.pdf#page=41), §13.8, the Hessian hypothesis and (13.73), p. 417, and the two segment displays and strict inequality in the proof of Lemma 13.41, p. 418.
