# A period obstruction for forcing along rotational characteristics

On the punctured real plane let $L=y\partial_x-x\partial_y$. For the two forcing terms $x$ and $x^2$, the global real $C^1$ solutions behave differently:

- All solutions of $Lu=x$ are $u(x,y)=-y+F(\sqrt{x^2+y^2})$, for arbitrary $F\in C^1((0,\infty))$.
- There is no single-valued $C^1$ solution of $Lu=x^2$ on the punctured plane. The obstruction already occurs on each circle of positive radius.

If a solution of the first equation is required to be $C^1$ on the whole plane, its radial term must have a finite limit at zero and $F'(r)\to0$ as $r\downarrow0$; these conditions also suffice.

## Depends on

- [Flow of a bounded linear operator](linear-flow.md)

## Proof depends on

- [Chain rule for Jacobian matrices](../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md)
- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Expansion

A good expansion links:

- A definition page for the first-order operator $L=y\partial_x-x\partial_y$ acting on $C^1$ functions on open subsets of the plane.
- A page for the characteristics of $L$: for $r>0$ the curve $\gamma_r(t)=(r\cos t,-r\sin t)$ has velocity $(y,-x)$, runs over the circle of radius $r$ and has period $2\pi$.
- A page for the derivative along a characteristic: for $C^1$ $u$, $\frac{d}{dt}u(\gamma_r(t))=(Lu)(\gamma_r(t))$.
- A page for the gradient of a radial function: for $F\in C^1((0,\infty))$, $\nabla F(|p|)=F'(|p|)\,p/|p|$ on the punctured plane.
- [Chain rule for Jacobian matrices](../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md), for derivatives along curves and of radial functions.
- [Mean value theorem for real functions](../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md), for constancy along characteristics and the extension at the origin.
- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md), for the period obstruction over one turn.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=49), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Section 2.1, Problem 5, printed p. 39, for the two equations $yu_x-xu_y=x$ and $yu_x-xu_y=x^2$ treated here, with the rotational field $y\partial_x-x\partial_y$. The main result is derived here.
