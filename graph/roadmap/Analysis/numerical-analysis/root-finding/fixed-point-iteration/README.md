# Fixed-point iteration

Iterating $x_{k+1} = g(x_k)$ to solve $g(p) = p$, the simplest scheme for a nonlinear equation $f(x) = 0$ rewritten as $x = x - c f(x)$ or in another fixed-point form. Near a fixed point with $|g'(p)| < 1$ the iteration converges for every nearby start, linearly with rate $|g'(p)|$; the contraction mapping argument behind it also gives existence and uniqueness of the fixed point on an interval mapped into itself.

- [Local convergence of fixed-point iteration](local-convergence-of-fixed-point-iteration.md)

## Related topics

- [Newton's method](../newton-s-method/README.md): the fixed-point iteration whose derivative vanishes at a simple root, hence faster than linear.
- [Bisection method](../bisection-method/README.md)
- [Quasi-Newton methods](../../optimization-methods/quasi-newton-methods/README.md)
