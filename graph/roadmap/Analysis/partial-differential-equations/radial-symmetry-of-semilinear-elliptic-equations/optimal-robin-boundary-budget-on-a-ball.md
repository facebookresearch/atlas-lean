# Uniform Robin strength uniquely maximizes the first eigenvalue of a ball at fixed boundary mean

Let $B=B(0,R)\subset\mathbb R^3$, $R>0$, and $S=\partial B$ with surface area measure $dS$. For a real continuous boundary coefficient $\beta$ write $b=|S|^{-1}\int_S\beta\,dS$. With outward normal convention $\partial_n u+\beta u=0$, define the lowest Robin level by

$$
 \lambda(\beta)=\inf_{0\ne u\in H^1(B;\mathbb R)}\frac{\int_B|\nabla u|^2\,dx+\int_S\beta|u|^2\,dS}{\int_B|u|^2\,dx}.
$$

Then $\lambda(\beta)\le\lambda(b)$, where $\lambda(b)$ is the level for the constant function $b$. Equality holds **only** if $\beta\equiv b$. No sign restriction on the boundary strength or its mean is required. The optimal level is

$$
 \lambda(b)=\begin{cases}
 z^2/R^2,&b>0,\quad 0<z<\pi,\quad z\cot z=1-bR,\\
 0,&b=0,\\
 -z^2/R^2,&b<0,\quad z>0,\quad z\coth z=1-bR.
 \end{cases}
$$

At the optimum every minimizing function is a scalar multiple of one strictly positive radial profile. The comparison concerns a fixed **mean**, not pointwise ordering of the two coefficients.

## Depends on

- [Rayleigh quotient](../p-lya-s-conjecture-on-laplacian-eigenvalues/rayleigh-quotient.md): here the numerator also has a boundary term and all nonzero $H^1$ tests are allowed; their boundary values are not required to vanish.
- [Sobolev class `W^{k,p}(U)`](../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md): use real square-integrable functions on the ball with square-integrable weak first derivatives.
- [Continuous derivatives up to the boundary](../../potential-theory/green-s-identities-and-green-s-functions/differentiability-up-to-the-boundary.md): for the smooth radial trial below the outward normal derivative is the ordinary increasing-radius derivative at $R$.

## Proof depends on

- [Euler–Lagrange equation](../../convex-analysis-and-variations/euler-lagrange-equation/euler-lagrange-equation.md): the radial eigenfunction equation for this quotient is $-(r w)^{\prime\prime}=\lambda(rw)$ for $r>0$, obtained from $\Delta w=w^{\prime\prime}+2w^\prime/r$ (or by varying the radial energy with weight $r^2$). For the three cases choose $w(r)=\sin(zr/R)/r$, $1$, or $\sinh(zr/R)/r$. At zero extend by the limit; the even power series gives a smooth function of position there. At the surface $w^\prime(R)+bw(R)=0$ gives the stated equations. The positive branch has $z<\pi$ and $w>0$ on the closed ball; the other two profiles are also strictly positive there. On $(0,\pi)$, $z\cot z$ decreases from one to $-\infty$ because $z-\sin z\cos z$ has derivative $2\sin^2z>0$. On $(0,\infty)$, $z\coth z$ increases from one to infinity because $\sinh z\cosh z-z$ has derivative $2\sinh^2z>0$. Thus the choices are unique.
- [Green's first identity](../../potential-theory/green-s-identities-and-green-s-functions/first-green-identity.md): let $\lambda$ be the number computed from $w$ and denote the numerator of the quotient by $Q_\beta$. For smooth $v$, expanding the square and integrating the term $\nabla w\cdot\nabla(v^2/w)$ gives $Q_b(v)-\lambda\|v\|_2^2=\int_B w^2|\nabla(v/w)|^2\,dx$. Thus $w$ attains the constant-coefficient infimum. Only its scalar multiples attain it, since a Sobolev function of zero gradient on a connected ball is constant (locally mollify and then use connectedness). In particular the same computation at $\min_S\beta$ bounds $Q_\beta$ below by a finite multiple of $\|v\|_2^2$.
- [Sobolev trace theorem on bounded C¹ domains](../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-trace-theorem.md): the identity extends by smooth approximation in $H^1$ and continuity of the trace on the smooth ball; multiplication and division by the fixed smooth positive $w$ are bounded on $H^1$. As the trace $w(R)$ is a nonzero constant, $Q_\beta(w)=Q_b(w)$, proving the bound. If equality holds, $Q_\beta(v)-\lambda\|v\|_2^2\ge0$ for every $v$ with equality at $w$. Substituting $w+\varepsilon v$ for arbitrary smooth $v$ forces the coefficient of $\varepsilon$ to vanish. By the equation and boundary condition for $w$ this coefficient is $2w(R)\int_S(\beta-b)v\,dS$. If $\beta-b$ were nonzero anywhere, a nonnegative smooth bump meeting the boundary in a neighborhood of strict sign would give a nonzero integral. Therefore $\beta=b$ everywhere.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=369), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §§13.1.1–13.1.3, (13.1.1)–(13.1.6), Theorem 13.1.4(ii), printed pp. 359–361, and Theorem 13.1.6(i), p. 362. Ivrii gives the Robin form, variational minimum and pointwise parameter monotonicity, using an inward normal. Finding radial Fourier expansions is posed as an exercise in Chapter 8, Problem 4, printed pp. 279–280; its introduction on p. 279 supplies the identity $(ru)_{rr}=r u_{rr}+2u_r$ for use in those problems. The fixed-mean optimization, equality condition and explicit optimum for either sign are deductions here.
