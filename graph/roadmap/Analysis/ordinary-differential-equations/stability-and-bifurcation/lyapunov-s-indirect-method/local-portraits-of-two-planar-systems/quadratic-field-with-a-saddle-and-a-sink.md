# A saddle and an attracting node for a planar quadratic field

The real autonomous system $x'=-y-x^2$, $y'=-x+y^2$ has exactly two equilibria. The origin is an unstable saddle, with Jacobian eigenvalues $-1$ and $1$. At $(1,-1)$ the eigenvalues are $-3$ and $-1$, and this equilibrium is an asymptotically stable node: solutions starting sufficiently close remain close and converge to $(1,-1)$ in forward time. This is a local attraction statement, not a claim that the node attracts every trajectory.

Instability here means there is a radius $\varepsilon>0$ such that initial points arbitrarily close to the equilibrium have a forward solution segment reaching distance at least $\varepsilon$.

## Depends on

- [The Euclidean plane](../../../../../Dynamics/low-dimensional-dynamics/poincar-bendixson-theorem/plane.md)
- [Is Saddle](../../lyapunov-s-direct-method/is-saddle.md)
- [Jacobian matrix](../../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)
- [Types of a planar linearization](../../../linear-systems-and-fundamental-matrices/linear-type.md)
- [Forward solution of an autonomous ODE](../is-forward-solution.md)
- [Lyapunov stability of a point](../is-lyapunov-stable.md): at the attracting equilibrium, sufficiently close initial states have forward solutions and remain arbitrarily close for all forward times.

## Proof depends on

- [The spectrum of a real 2 × 2 matrix is its set of characteristic roots](../../../linear-systems-and-fundamental-matrices/mem-spectrum-iff-is-char-root.md): at a stationary point $y=-x^2$ and $x=y^2$, giving $x(x^3-1)=0$. The Jacobian has rows $(-2x,-1)$ and $(-1,2y)$. At the two points its characteristic polynomials are $\lambda^2-1$ and $(\lambda+1)(\lambda+3)$, respectively.
- [Lyapunov's indirect method, instability](../exists-unstable-of-has-fderiv-at.md): the positive eigenvalue gives instability of the origin; the opposite eigenvalue gives the saddle signature.
- [Lyapunov's indirect method with existence of solutions](../exists-solution-and-decay-of-cont-diff-a.md): the smooth field has a Hurwitz Jacobian at $(1,-1)$, so every sufficiently close initial point has a forward solution and the local exponential bound gives Lyapunov stability and convergence. This bound by itself does not distinguish a node from a spiral sink.

## Expansion

Attach the local nonlinear node classification for distinct negative real eigenvalues used in Lebl’s Table 8.1 and Example 8.2.1 (p. 358); the linked instability and decay estimates settle stability, not the shape of the nonlinear portrait.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §8.2.2, Table 8.1 and Example 8.2.1, pp. 358–359; Figure 8.3, p. 359.
