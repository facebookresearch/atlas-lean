# Legendre value at a realized slope

Let $\Omega\subseteq\mathbb R^n$ be open and convex and let $f:\Omega\to\mathbb R$ be $C^2$. Assume the Hessian is positive definite at every point: $D^2f(z)[h,h]>0$ for $z\in\Omega$ and nonzero $h\in\mathbb R^n$. Use the Euclidean dot product to represent $Df(x)$ by the gradient $\nabla f(x)$. For $p$ in the gradient image $\Omega^*=\nabla f(\Omega)$ let $x$ be the unique point with $\nabla f(x)=p$. The Legendre transform on this image is the real-valued function

$$f^*(p)=x\cdot p-f(x).$$

In one dimension the slope $p=f'(x)$ specifies the point of evaluation: the transform subtracts the height $f(x)$ from the height $px$ of the line of slope $p$ through the origin.

## Depends on

- [Hessian matrix](../../../../real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Convex set](../../../../../Geometry/convex-geometry/convex-set.md)
- [The dot product with a fixed vector](../../../../real-functions/multivariable-calculus/gradient/dot-l.md)

## Proof depends on

- [Gradient diffeomorphism onto its image](gradient-diffeomorphism-onto-its-image.md): the inverse gradient specifies a unique evaluation point for each slope in its image.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 13](https://www.math.ucdavis.edu/~hunter/book/ch13.pdf#page=41), §13.8, Definition 13.42 and Example 13.43, printed p. 418, with the domain in (13.73) on p. 417.

## Related topics

- [Fenchel conjugate](../fenchel-conj.md): the supremum definition is extended-real valued on the full dual; the formula here is defined on the gradient image.
