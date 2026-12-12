# A period obstruction for forcing along rotational characteristics

On the punctured real plane let $L=y\partial_x-x\partial_y$. For the two forcing terms $x$ and $x^2$, the global real $C^1$ solutions behave differently:

- All solutions of $Lu=x$ are $u(x,y)=-y+F(\sqrt{x^2+y^2})$, for arbitrary $F\in C^1((0,\infty))$.
- There is no single-valued $C^1$ solution of $Lu=x^2$ on the punctured plane. The obstruction already occurs on each circle of positive radius.

If a solution of the first equation is required to be $C^1$ on the whole plane, its radial term must have a finite limit at zero and $F'(r)\to0$ as $r\downarrow0$; these conditions also suffice.

## Depends on

- [Flow of a bounded linear operator](linear-flow.md): the characteristic field is the linear planar field with matrix $J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$. Its flow consists of clockwise rotations: $J^2=-I$ gives $e^{tJ}=I\cos t+J\sin t$.

## Proof depends on

- [Chain rule for Jacobian matrices](../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): along the orbit $\gamma_r(t)=(r\cos t,-r\sin t)$ the chain rule gives $(u\circ\gamma_r)^\prime=(Lu)\circ\gamma_r$. Since $L(-y)=x$, subtracting $-y$ gives a function constant on each orbit, hence equal to its value $F(r)$ at $(r,0)$. The trace there is $C^1$ for $r>0$. Conversely $Lr=0$, so every listed function solves the first equation. A radial $C^1$ extension has zero gradient at zero by invariance under reflection through zero. Continuity of the gradient on the positive axis forces $F^\prime(r)\to0$. Conversely, after defining $F(0)$ by the finite limit, the mean value theorem gives $F(r)-F(0)=o(r)$; the gradient off zero is $F^\prime(r)(x,y)/r$, which also tends to zero. This proves the extension criterion.
- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): for the second equation the integral of $(u\circ\gamma_r)^\prime$ over $[0,2\pi]$ would equal $\int_0^{2\pi} r^2\cos^2 t\,dt=\pi r^2$. Yet $\gamma_r(0)=\gamma_r(2\pi)$, so the integral has to be zero. This contradicts $r>0$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=49), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Section 2.1, Problem 5, printed p. 39. Finding the general solutions and explaining the failed case are posed as an exercise there. This page treats the two equations with the rotational field $y\partial_x-x\partial_y$.
