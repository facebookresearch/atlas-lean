# Exterior energy of a radial wave beyond a moving sphere

For the unit-speed wave equation on $\mathbb R^3$, take real smooth radial displacement $f(|x|)$ and velocity $g(|x|)$, both supported in $|x|\le R$ for some $R>0$. Let $u$ be the free solution. For $s\in\mathbb R$ set

$$
 F(s)=\tfrac12 s f(|s|)+\tfrac12\int_s^\infty y g(|y|)\,dy.
$$

Fix any $a\in\mathbb R$. For $t>\max(R,-a)$, the energy outside the sphere $|x|=t+a$ is exactly

$$
 \frac12\int_{|x|>t+a}\big(|u_t(t,x)|^2+|\nabla u(t,x)|^2\big)\,dx
 =4\pi\int_a^\infty |F'(s)|^2\,ds+\frac{2\pi |F(a)|^2}{t+a}.
$$

Thus its limit as $t\to\infty$ is the first term on the right. If $F(a)\ne0$, the exterior energy strictly decreases to that limit; if $F(a)=0$, it already equals the limit at every such time.

## Depends on

- [Classical wave Cauchy problem in Euclidean space](classical-wave-cauchy-problem.md): $u$ solves $u_{tt}=\Delta u$ with $u(0,x)=f(|x|)$ and $u_t(0,x)=g(|x|)$. The integral is the physical wave energy, with the factor $1/2$ before both terms.

## Proof depends on

- [Kirchhoff’s formula for the three-dimensional wave equation](kirchhoff-formula.md): the spherical-mean formula is unchanged by rotating $x$ since the data are rotation invariant. Write $u(t,x)=U(t,r)$ with $r=|x|$. For $r>0$ direct differentiation gives $\Delta u=U_{rr}+2U_r/r$. Therefore $w(t,r)=rU(t,r)$ solves $w_{tt}=w_{rr}$. Along a fixed diameter the smooth solution is even in its signed radial coordinate, so $w$ extends smoothly as an odd solution across zero. Its line data are the odd functions $s f(|s|)$ and $s g(|s|)$.
- [D'Alembert's formula for the wave equation on the line](../../../wave-equation-on-the-line/d-alembert-s-formula.md): the line solution is half the sum of the displacement data at $r-t$ and $r+t$, plus half the integral of the velocity data between these points. On $r\ge t+a>0$ and $t>R$ one has $r+t>R$. Thus $w(t,r)=F(r-t)$ there; the same computation holds in a neighborhood of each point since $r+t>R$ is strict. The profile $F$ vanishes for $s>R$ and also for $s<-R$ since the velocity integrand is odd. Put $s=r-t$. Then $rU_t=-F^{\prime}(s)$ and $rU_r=F^{\prime}(s)-F(s)/r$. Spherical integration contributes $4\pi r^2\,dr$, and $|\nabla u|^2=|U_r|^2$. In the sum of the two squares one obtains $2|F^{\prime}(s)|^2-\partial_r(F(r-t)^2/r)$. Integrating in $r$ from $t+a$ to infinity, the upper boundary term vanishes by compact support and the lower one is positive. Multiplication by $2\pi$ gives the asserted identity, monotonicity and limit.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=303), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). Explaining radial symmetry and solving the listed radial-data cases using the identity for the second derivative of the radius times the solution is posed as an exercise in Chapter 9, Problem 1, printed pp. 293–294 (reduction hint on p. 293). Carrying out the substitution and using the line wave formula on initial data is posed as an exercise in §2.3, Problem 6(a)–(c), printed pp. 50–51; the line formula is (2.3.14), printed p. 47. Equation (9.2.2), printed p. 289, gives the local energy density and conservation law. The exterior integral, its finite-radius correction, and its late-time limit are deductions here, not conclusions of the exercises.
