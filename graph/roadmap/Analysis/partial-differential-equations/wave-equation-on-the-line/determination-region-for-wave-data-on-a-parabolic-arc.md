# Where wave data on a parabolic arc determine the solution

Consider all real $C^2$ solutions of $u_{tt}=u_{xx}$ on the plane that satisfy the following data, with the first coordinate denoting position:

$$
u(s,s^2/2)=s^3,\qquad u_t(s,s^2/2)=2s\qquad (-1\le s\le1).
$$

They agree exactly on the closed parallelogram

$$
-\tfrac12\le x+t\le\tfrac32,\qquad -\tfrac32\le x-t\le\tfrac12.
$$

There the common value is $u(x,t)=2xt$. This polynomial is a solution on the whole plane, but at **each** point outside the parallelogram another global smooth solution with the same data takes a different value.

## Depends on

- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the equation and the two traces refer to a twice continuously differentiable function, with $u_t$ the time derivative at fixed position, not the tangent derivative along the arc.

## Proof depends on

- [D'Alembert's formula for the wave equation on the line](d-alembert-s-formula.md): apply the line formula to the horizontal traces at $t=0$ of any global solution. By splitting its interval integral at $0$ in primitive coordinates, it has the form $F(x+t)+G(x-t)$. Conversely any two $C^2$ profiles give a classical wave. Along the arc put $a=s+s^2/2$, $b=s-s^2/2$. The velocity trace gives $F^{\prime}(a)-G^{\prime}(b)=2s$. The displacement trace differentiated along the arc gives $(1+s)F^{\prime}(a)+(1-s)G^{\prime}(b)=3s^2$. Adding and subtracting yields $F^{\prime}(a)=s^2/2+s=a$ and $G^{\prime}(b)=s^2/2-s=-b$.
- [Mean value theorem for real functions](../../real-functions/differential-calculus/mean-value-theorem.md): both $a(s)$ and $b(s)$ are strictly increasing on $[-1,1]$. Their images are the two closed intervals in the statement; the slopes $1+s$ and $1-s$ vanish only at opposite endpoints. Thus $F(a)-a^2/2$ and $G(b)+b^2/2$ are constant on the respective images, and the constants sum to zero by the trace at $s=0$. This gives $((x+t)^2-(x-t)^2)/2=2xt$. If one coordinate is outside its interval, add to its profile a smooth bump supported in that complement and nonzero at that coordinate. Neither trace changes, including at the endpoints. The restriction on $s$ keeps the characteristic coordinates one-to-one; extending the arc past a tangency can repeat a coordinate, imposing consistency conditions rather than a new free datum.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=61), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). The solution and its region of uniqueness are posed as an exercise in §2.3, Problem 8, (2.3.14)–(2.3.16), printed p. 51. The two-profile decomposition is derived in §2.3, (2.3.7), printed p. 46.
