# Radial Robin heat flow from a linear temperature in the unit ball

In the unit ball of $\mathbb R^3$ consider $u_t=\Delta u$, $\partial_r u+u=0$ at $r=1$ and initial temperature $u(x,0)=|x|$, where $r=|x|$. Take the initial trace in $L^2$ of the ball, with classical derivatives through the boundary at positive times. Write $k_n=(n+\tfrac12)\pi$ and $b_n=4(-1)^n/k_n^2-4/k_n^3$ for integers $n\ge0$. The unique solution is radial and, for $t>0$, is given by

$$u(r,t)=\sum_{n=0}^\infty b_n e^{-k_n^2t}\,\frac{\sin(k_n r)}{r}.$$

At $r=0$ the quotient is interpreted as $k_n$. The Robin condition is imposed for positive time, not on the initial datum at the corner $r=1,t=0$.

## Depends on

- [Continuous derivatives up to the boundary](../../../potential-theory/green-s-identities-and-green-s-functions/differentiability-up-to-the-boundary.md): the normal derivative on the sphere is the outward radial derivative; boundary smoothness is needed only at positive times.

## Proof depends on

- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): on any compact positive-time interval the continuous temperature, its time derivative and hence the derivative of its square are bounded on the closed ball. This permits differentiating the energy integral used below.
- [The sine Hilbert basis of $L^2([0, 1])$](../../../ordinary-differential-equations/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md): put $v=ru$. For a radial profile, $r\Delta u=(ru)_{rr}$ away from zero, so $v_t=v_{rr}$, $v(0,t)=0$ and $v_r(1,t)=0$. Its initial datum is $r^2$. Stretch the unit-interval sine basis to $(0,2)$ and extend $r^2$ evenly across $1$. Reflection $r\mapsto2-r$ multiplies the $j$th sine $\sin(j\pi r/2)$ by $(-1)^{j+1}$, so only odd $j$ remain, giving all the half-integer modes on $(0,1)$. Their squared norms on $(0,1)$ are $1/2$. Integrating twice by parts gives $2\int_0^1 r^2\sin(k_n r)\,dr=4\sin(k_n)/k_n^2-4/k_n^3=b_n$.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): each mode evolves by $e^{-k_n^2t}$. At fixed positive time exponential decay dominates all frequency powers. At the center use $\sin(k r)/r=k\int_0^1\cos(krs)\,ds$: this is even and smooth in $r$ and all radial derivatives have polynomial bounds in $k$. In particular the radial sum has first derivative zero at zero and a continuous second derivative there, so its radial extension is $C^2$ at the center (use $u_r/r\to u_{rr}(0,t)$ in the Cartesian Hessian). Termwise verification extends the PDE there by continuity. The $L^2(0,1)$ convergence of $v$ to $r^2$ at time zero follows by comparing first finitely many Fourier coefficients and then the square-summable tail. The squared error for $u$ in the ball is $4\pi$ times that for $v$ on the interval.
- [Green's first identity](../../../potential-theory/green-s-identities-and-green-s-functions/first-green-identity.md): for any real difference $w$ with zero initial trace, integration by parts gives $\frac12\frac{d}{dt}\int_{B_1}w^2=-\int_{B_1}|\nabla w|^2-\int_{\partial B_1}w^2\le0$. Integrate from positive time $\varepsilon$ and let $\varepsilon\downarrow0$ using convergence to zero in $L^2$. This proves uniqueness without assuming radiality; rotations preserve the problem and hence its solution.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=290), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Chapter 8, Problem 4(h), printed pp. 279–280. The radial Fourier-series solution is posed as an exercise in Problem 4; part (h) prescribes the unit-sphere Robin condition and initial radius. The computation above uses an $L^2$ initial trace.
