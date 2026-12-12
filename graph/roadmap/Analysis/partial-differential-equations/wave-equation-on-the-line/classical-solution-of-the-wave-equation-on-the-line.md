# Classical solution of the Cauchy problem for the wave equation on the line

Let $f, g : \mathbb{R} \to \mathbb{R}$ and $h : \mathbb{R}^2 \to \mathbb{R}$, and write points of $\mathbb{R}^2$ as $(t, x)$, with $t$ the time and $x$ the position. A classical solution of the Cauchy problem

$$
u_{tt} = u_{xx} + h, \qquad u(0, \cdot) = f, \qquad u_t(0, \cdot) = g
$$

is a twice continuously differentiable function $u : \mathbb{R}^2 \to \mathbb{R}$ such that $u_{tt}(t, x) = u_{xx}(t, x) + h(t, x)$ for every $(t, x) \in \mathbb{R}^2$, and $u(0, x) = f(x)$ and $u_t(0, x) = g(x)$ for every $x \in \mathbb{R}$. Time runs over all of $\mathbb{R}$, negative times included. When $h = 0$ this is the Cauchy problem for the homogeneous wave equation $u_{tt} = u_{xx}$; for nonzero $h$ the equation is forced.

## Expansion

Statement prerequisites:

- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Partial derivative along a coordinate axis](../../real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)

## Sources

- B. K. Driver, *Analysis Tools with Applications*, lecture notes, University of California San Diego (file dated June 9, 2003), §37.1, Eq. (37.12), p. 791 (homogeneous problem), and Eq. (37.14), p. 793 (forced problem); solutions are twice continuously differentiable on $\mathbb{R}^2$ as in the proofs of Theorems 37.9 and 37.11, pp. 791–794, in the [author's copy of Parts XI and after](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf).
