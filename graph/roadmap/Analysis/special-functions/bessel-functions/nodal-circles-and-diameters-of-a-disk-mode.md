# Nodal circles and diameters of a separated Dirichlet disk mode

Let $b>0$, let $m\ge0$ be an integer, and list the positive zeros of the first-kind Bessel function $J_m$ in increasing order as $j_{m,1}<j_{m,2}<\cdots$ (they are isolated). Let $q\ge1$ be an index for which $j_{m,q}$ exists, and put $k=j_{m,q}/b$. On the disk $x^2+y^2<b^2$, the real separated mode

$$u(r,\theta)=J_m(kr)\cos(m\theta)$$

solves $-\Delta u=k^2u$ and vanishes at $r=b$. Its **interior nodal set** consists of the concentric circles $r=b\,j_{m,h}/j_{m,q}$ for $1\le h<q$, together with the $m$ diameters on the lines

$$\theta=\frac{(2\ell+1)\pi}{2m}\pmod\pi,\qquad 0\le\ell<m,$$

when $m\ge1$. For $m=0$ there are no diameters and the center is not a zero. For $m\ge1$ the center belongs to the diameters. The boundary circle is not counted as an interior nodal circle. The description is for this separated mode, not an arbitrary combination of eigenfunctions.

## Depends on

- [Bessel function of the first kind](bessel-j.md): $J_m$ has integer order here; positive zeros exclude the zero at the origin for $m>0$.
- [Laplacian on a vector space as a sum of second directional derivatives](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md): the operator is the ordinary Cartesian Laplacian in two real variables; the Dirichlet condition prescribes zero value at the rim.
- [A holomorphic function not identically zero has finitely many zeros in a disc](../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/finite-zeros-in-ball-of-not-identically.md): applied to the entire function $z^{-m}J_m(z)$, which takes the value $1/(2^m m!)\neq0$ at $z=0$ by the series on the first-kind page, it leaves finitely many zeros of $J_m$ in every disc and none near $0$ other than the origin, so the positive zeros can be indexed increasingly.

## Proof depends on

- [Termwise higher derivatives on a real interval](../../calculus-in-normed-spaces/analytic-maps/real-termwise-derivatives/has-sum-iterated-real-deriv-of-power-ser.md): with $k=2$ and radius $+\infty$, the first-kind series in $r$, and the power series in $r^2=x^2+y^2$ used at the center, may be differentiated twice term by term; this justifies substituting the series into the radial equation and the smoothness at the center.
- [Chain rule for Jacobian matrices](../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): writing the Cartesian derivatives in $x=r\cos\theta$, $y=r\sin\theta$ gives $\Delta=\partial_r^2+r^{-1}\partial_r+r^{-2}\partial_\theta^2$ for $r>0$. The angular second derivative is $-m^2\cos(m\theta)$, so the radial equation is $r^2R^{\prime\prime}+rR^\prime+(k^2r^2-m^2)R=0$. The first-kind series satisfies it: in the series $R=\sum_{h\ge0}c_h r^{m+2h}$ the coefficients obey $4h(m+h)c_h=-k^2c_{h-1}$ for $h\ge1$. The mode extends smoothly through the center, since $r^m\cos(m\theta)=\operatorname{Re}(x+iy)^m$ and the remaining power series in $r^2=x^2+y^2$ is entire. Continuity extends the equation there.
- [Recurrence of the gamma function](../gamma-function/gamma-function-recurrence.md): the gamma recurrence on positive integers gives the coefficient ratio above and the nonzero leading coefficient of $r^m$. The radial argument increases from $0$ to $j_{m,q}$ with constant positive derivative $k$, so it takes each earlier positive zero at precisely the stated radius and the final zero at the rim. Away from the center and those circles, only the cosine can vanish: for $m>0$ its $2m$ zero rays pair into opposite rays. For $m=0$ the cosine is one and $J_0(0)=1$; for $m>0$ the series starts at order $m$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=389), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.3, Example 13.3.3(a), printed p. 379 (circular nodal grid for a separated Dirichlet disk mode); §8.2.1, (8.2.2)–(8.2.5), pp. 274–275 (angular equation, ordinary Bessel mode and zero at the rim); §6.3.1, (6.3.1)–(6.3.3), p. 219 (Cartesian-to-polar Laplacian).
