# A monomial attains the Cauchy coefficient estimate

Fix a center $p\in\mathbb C$, a radius $r>0$ and an integer $n\ge 0$. If $f$ is holomorphic on an open neighborhood of $\{|z-p|\le r\}$, let $c_n$ be its $n$th Taylor coefficient about $p$. Knowing only that the supremum of $|f|$ on $|z-p|=r$ is $M$, the best possible upper bound on $|c_n|$ is $M/r^n$.

Indeed, for every $M\ge 0$ the polynomial

$$f(z)=M\left(\frac{z-p}{r}\right)^n$$

is such that the supremum of $|f|$ on that circle is $M$ and $|c_n|=M/r^n$.

## Depends on

- [Closed Disc](../../../potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem7040/closed-disc.md): the function is holomorphic on a neighborhood of the closed disc, not merely at the center.
- [Holomorphic function](../cauchy-riemann-equations/holomorphic-function.md): the domain of holomorphy contains the circle on which the data are bounded.
- [Extended supremum norm on a set](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/sup-norm-on.md): the prescribed quantity is the boundary supremum norm.
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md): in powers of the translated variable the displayed polynomial has coefficient $M/r^n$ in degree $n$.

## Proof depends on

- [A function holomorphic on a closed disc is the sum of its Cauchy power series](differentiable-on-has-f-power-series-on-ball.md): on the disc the Taylor coefficients are the coefficients furnished by the circle integral.
- [Cauchy's estimate for the coefficients of the Cauchy power series](../contour-integrals-and-antiderivatives/norm-cauchy-power-series-le.md): bounding the mean modulus by its boundary supremum gives the upper bound in the scalar case.
- [Multiplication in polar form](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/multiplication-in-polar-form.md): multiplicativity of modulus gives $|(z-p)^n|=r^n$ on the circle. The displayed coefficient therefore attains the upper bound for the prescribed boundary norm.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=79), v1.10 (November 5, 2026), §3.3, Theorem 3.3.8 and the sharpness example immediately following its proof, printed p. 79.
