# Travel-time ray equation and its first integral for a stratified speed

Let $x_1<x_2$ and consider $C^2$ graphs $y=u(x)$ joining $(x_1,y_1)$ to $(x_2,y_2)$. Let $c(x,y)>0$ be a $C^2$ speed on a neighborhood of the graph. The travel time is

$$T[u]=\int_{x_1}^{x_2}\frac{\sqrt{1+u'(x)^2}}{c(x,u(x))}\,dx.$$

A graph is stationary under smooth variations fixing the endpoints if and only if it solves, in the interior,

$$c(x,u)\,u''=(1+u'^2)\bigl(u'c_x(x,u)-c_y(x,u)\bigr).$$

When the speed depends only on height, every such ray satisfies the first integral

$$\frac{1}{c(u)\sqrt{1+u'^2}}=K,\qquad K>0.$$

On each subarc where $u'$ has fixed nonzero sign this gives $u'=\pm\sqrt{1/(K^2c(u)^2)-1}$ with that sign. This is a stationarity condition, not an assertion that every stationary ray minimizes travel time.

## Depends on

- [Variational extremum](../../convex-analysis-and-variations/euler-lagrange-equation/is-variational-extremum.md): here stationarity means vanishing first variation of travel time for every smooth endpoint-fixing variation. It suffices for necessity to use variations supported in the interior.
- [Partial derivative of the Lagrangian in position](../../convex-analysis-and-variations/euler-lagrange-equation/lagrangian-partial-x.md): the position variable in the Lagrangian is the vertical coordinate $y$. Horizontal position $x$ is the independent variable; $p$ below denotes slope, not position.

## Proof depends on

- [Euler–Lagrange equation](../../convex-analysis-and-variations/euler-lagrange-equation/euler-lagrange-equation.md): write $n=1/c$ and $L(x,y,p)=n(x,y)\sqrt{1+p^2}$. The Euler–Lagrange equation is $(nu^\prime/\sqrt{1+u^{\prime 2}})^\prime=n_y\sqrt{1+u^{\prime 2}}$. This is local along the graph: a smooth cutoff supported in the speed domain and equal to one near an interior graph segment allows the usual whole-space form of the rule there. Expanding the derivative gives $nu^{\prime\prime}=(1+u^{\prime 2})(n_y-u^\prime n_x)$, which gives the displayed speed equation. Conversely, integrating $L_y h+L_p h^\prime$ by parts shows that the equation kills the first variation because $h$ vanishes at both ends.
- [Chain rule for Jacobian matrices](../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): along a stationary ray the derivative of $u^\prime L_p-L$ is $u^\prime((L_p)^\prime-L_y)-L_x=-L_x$. For $c=c(y)$ the last partial derivative is zero; the quantity being differentiated is $-n(u)/\sqrt{1+u^{\prime 2}}$. Its negative is the strictly positive constant $K$. Solving its square on a strictly monotone arc gives the stated first-order equation without dividing by $u^\prime$ at a turning point.

## Related topics

- [Refractive snell from stationary](../../../Physics/waves-and-acoustics/geometrical-optics/refractive-snell-from-stationary.md): the related interface problem varies a single crossing point between two regions of constant speed, not a smooth ray in a continuously varying medium.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=335), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Chapter 10, Problem 3(a)–(b), (4), printed p. 325. Writing the ray equation and reducing it to first order for a height-dependent speed are posed as an exercise in Problem 3. The fixed-endpoint Euler equation and the autonomous first integral are §10.1, Theorem 10.1.2, (10.1.9), and Remark 10.1.4(c)–(d), (10.1.11)–(10.1.12), p. 298.
