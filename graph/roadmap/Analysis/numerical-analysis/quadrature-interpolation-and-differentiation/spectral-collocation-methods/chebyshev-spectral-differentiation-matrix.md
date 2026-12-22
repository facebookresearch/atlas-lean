# Chebyshev spectral differentiation matrix

Let $n \ge 0$ and let $x_j = \cos(j\pi/n)$, $j = 0, \dots, n$, be the Chebyshev (extreme) points, in order from $\cos 0$ to $\cos \pi$; at grid order zero the one node is $x_0 = 1$. The *Chebyshev spectral differentiation matrix* $D_n$ is the complex $(n+1) \times (n+1)$ matrix whose column $j$ is the derivative of the [Chebyshev interpolant](../../../approximation-theory/chebyshev-series-and-interpolation/cheb-interp.md) $q_j$ of the $j$-th unit vector, the polynomial of degree at most $n$ with $q_j(x_k) = \delta_{jk}$, evaluated at each node:

$$(D_n)_{ij} = q_j'(x_i), \qquad i, j = 0, \dots, n.$$

At grid order zero the matrix is zero.

Its [action on sampled values](cheb-differentiation-mul-vec.md), its [exactness on polynomials](cheb-differentiation-mul-vec-polynomial.md) of degree at most $n$, [higher derivatives by its powers](cheb-differentiation-pow-mul-vec.md) and the [vanishing of its $(n+1)$-st power](cheb-differentiation-pow-succ-eq-zero.md) have pages of their own.

## Sources

- L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial Differential Equations*, unpublished text, 1996, available from the author's web page, Section 8.2, "Chebyshev differentiation matrices": the definition (8.2.1) by polynomial interpolation, the matrices $D_1$, $D_2$, $D_3$, the remark that they are not normal, and Exercise 8.2.1 (nilpotency). <https://people.maths.ox.ac.uk/trefethen/pdetext.html>
