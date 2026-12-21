# A square-root mode where Dirichlet and conormal data meet on a straight edge

Let $D=(0,2)\times(0,1)$ and prescribe zero values on the two vertical sides and on $y=0$, $1<x<2$. Leave the rest of the boundary free. For the energy

$$
\int_D (u_x^2-u_xu_y+u_y^2-2fu)\,dx\,dy
$$

there is a real $f\in C^\infty(\overline D)$, zero near $(1,0)$, for which the unique energy minimizer is in $H^1(D)$ but not $H^2(D)$. The obstruction occurs at the switch of boundary conditions, not at a corner of the rectangle. The energy space is the $H^1$ closure of smooth functions on the closed rectangle vanishing on the prescribed sides and half-side.

Near the switch put $X=x-1+y/2$, $Y=\sqrt3\,y/2$ and $X+iY=r e^{i\theta}$, $0<\theta<\pi$. The minimizer in this example is exactly $r^{1/2}\sin(\theta/2)$ there. Its gradient belongs locally up to the switch to $L^p$ for $1\le p<4$, but not for $p\ge4$.

## Depends on

- [Sobolev class `W^{k,p}(U)`](../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md): $H^k=W^{k,2}$; lack of $H^2$ means that the second weak derivatives are not all square-integrable in the domain, even locally up to the switching point.

## Proof depends on

- [Chain rule for Jacobian matrices](../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): the energy matrix is $M=\left(\begin{smallmatrix}1&-1/2\\-1/2&1\end{smallmatrix}\right)$. Its differential operator $L=\operatorname{div}(M\nabla)=\partial_x^2-\partial_x\partial_y+\partial_y^2$ becomes $(3/4)(\partial_X^2+\partial_Y^2)$ in the indicated coordinates. The outward flux at the bottom is $u_x/2-u_y=-(\sqrt3/2)u_Y$. Hence the right ray requires zero value and the left ray zero normal derivative. The harmonic angular factor $\sin(\theta/2)$ vanishes at zero and its derivative vanishes at $\pi$. Choose a smooth radial cutoff equal to one near zero and supported in $r<1/4$. Its product $u$ with this mode has the required traces: on the left ray the cutoff has zero $Y$ derivative too, and away from the bottom the support misses the other sides.
- [Green's first identity](../green-s-identities-and-green-s-functions/first-green-identity.md): set $f=-Lu$ in $D$. This is smooth up to the boundary: near the switch it is identically zero, and on the cutoff annulus the mode extends smoothly across either open ray locally. The polar gradient of the uncut mode has length $1/(2\sqrt r)$, so $u$ has finite energy. It belongs to the stated energy space: smoothly cut it off to zero for $r<\varepsilon$ and leave it unchanged for $r>2\varepsilon$. The discarded squared gradient integral is $O(\varepsilon)$, including the cutoff term because $|u|\le\sqrt r$ and the cutoff derivative is $O(1/\varepsilon)$. Integrate by parts with a smooth admissible test $v$, first deleting $r\le\varepsilon$. On the prescribed boundary $v=0$ and on the free boundary the flux vanishes. The new half-ellipse boundary term is $O(\sqrt\varepsilon)\|v\|_\infty$ by its length and the gradient bound. Green’s identity applies piecewise on the smooth arcs (their finitely many endpoints contribute nothing). Passing to the limit gives $\int_D M\nabla u\cdot\nabla v=\int_D fv$, and density gives this for all admissible $v$.
- [Dirichlet form of a gradient operator](../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/gradient-form.md): the energy increment at $u$ equals $\int_D M\nabla v\cdot\nabla v$, at least $\tfrac12\int_D|\nabla v|^2$. A constant admissible variation is zero: for smooth variations vanishing on the left vertical side, integration from that side and Cauchy–Schwarz bound the $L^2$ norm by twice the gradient norm, and this passes to the closure. This proves uniqueness. The fixed invertible change of coordinates preserves local integrability thresholds. The squared Hessian norm of $\operatorname{Im}\sqrt{X+iY}$ is twice $|(-1/4)(X+iY)^{-3/2}|^2$, by direct differentiation, and its area integral diverges at zero. For the first derivatives the integral instead compares with $\int_0^{r_0}r^{1-p/2}\,dr$, giving the stated threshold and logarithmic divergence at four.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=337), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). Computing the stationary equation and boundary conditions is posed as an exercise in Chapter 10, Problem 10, printed p. 327; see §10.4.1, (10.4.1)–(10.4.3), p. 310, and §6.5.2, (6.5.10)–(6.5.14), pp. 232–233, for angular separation in a sector. The coordinate change, the choice of smooth forcing and the failure of second-order regularity are deductions for this mixed-boundary problem.
