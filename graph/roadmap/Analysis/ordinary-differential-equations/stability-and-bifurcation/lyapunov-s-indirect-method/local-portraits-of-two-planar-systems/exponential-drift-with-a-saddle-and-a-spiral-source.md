# A saddle and a spiral source in a system with exponential drift

For the real autonomous system $x'=y+y^2e^x$, $y'=x$, the only equilibria are $(0,0)$ and $(0,-1)$. The first is an unstable saddle, with eigenvalues $-1,1$. The second is an unstable spiral source; its Jacobian eigenvalues are $(1+i\sqrt3)/2$ and $(1-i\sqrt3)/2$. These types concern the flow near each equilibrium, not the existence of periodic orbits elsewhere in the plane.

Instability here means there is a radius $\varepsilon>0$ such that initial points arbitrarily close to the equilibrium have a forward solution segment reaching distance at least $\varepsilon$.

## Depends on

- [The Euclidean plane](../../../../../Dynamics/low-dimensional-dynamics/poincar-bendixson-theorem/plane.md)
- [Is Saddle](../../lyapunov-s-direct-method/is-saddle.md)
- [Jacobian matrix](../../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)
- [Types of a planar linearization](../../../linear-systems-and-fundamental-matrices/linear-type.md)
- [Characteristic roots of a planar linear system](../../../linear-systems-and-fundamental-matrices/is-char-root.md)

## Proof depends on

- [The spectrum of a real 2 × 2 matrix is its set of characteristic roots](../../../linear-systems-and-fundamental-matrices/mem-spectrum-iff-is-char-root.md): stationarity gives $x=0$ and $y(1+y)=0$. The Jacobian has rows $(y^2e^x,1+2ye^x)$ and $(1,0)$, giving characteristic polynomials $\lambda^2-1$ and $\lambda^2-\lambda+1$.
- [Trace–determinant classification of a planar linearization](../../../linear-systems-and-fundamental-matrices/linear-type-2.md): the negative determinant at the origin gives a saddle linearization. At the second point the positive trace and negative discriminant give an unstable focus linearization.
- [Lyapunov's indirect method, instability](../exists-unstable-of-has-fderiv-at.md): at each point an eigenvalue has positive real part, so nearby solution segments can leave a fixed small neighborhood. This instability alone is not the assertion that trajectories spiral.

## Expansion

Attach the local nonlinear spiral classification from Table 8.1 (p. 358) used for the nonreal pair in Example 8.2.2; the trace–determinant calculation classifies the linearization.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §8.2.2, Example 8.2.2, p. 359 and Figure 8.4, p. 360, using the local classification in Table 8.1, p. 358.
