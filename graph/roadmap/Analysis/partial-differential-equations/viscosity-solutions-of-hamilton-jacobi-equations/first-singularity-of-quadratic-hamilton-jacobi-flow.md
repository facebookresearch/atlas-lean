# First loss of classical regularity for quadratic Hamilton–Jacobi flow

Let $d\ge1$ and let $g\colon\mathbb R^d\to\mathbb R$ be smooth, nonconstant and $\mathbb Z^d$-periodic. Consider

$$
 u_t+\tfrac12|\nabla_x u|^2=0,\qquad u(x,0)=g(x).
$$

Set $m=\min_{y\in[0,1]^d}\lambda_{\min}(D^2g(y))$. Then $m<0$, and $T=-1/m$ is the maximal forward classical time in the periodic $C^2$ class: the solution is smooth for $0\le t<T$, but none extends through $T$ as a $C^2$ solution. The Hopf–Lax value

$$
 U(x,t)=\min_{y\in\mathbb R^d}\left\{g(y)+\frac{|x-y|^2}{2t}\right\}
$$

is still defined for all $t>0$. Before $T$ the minimizer is the unique $y$ satisfying $x=F_t(y):=y+t\nabla g(y)$, and $u=U$. For $A=D^2g(y)$,

$$
 D_x^2u(F_t(y),t)=A(I+tA)^{-1}.
$$

In particular, if $D^2g(y_*)v=mv$ for a unit $v$, the directional second derivative along $x=F_t(y_*)$ is exactly $-1/(T-t)$. For constant $g$, the solution is constant for all times instead.

## Depends on

- [Viscosity solution of a first-order equation](is-viscosity-solution.md): for the evolution equation the test variables are $(x,t)$; the assertion about loss of regularity concerns a classical solution, not failure of the viscosity solution to exist.

## Proof depends on

- [The Hopf–Lax formula](hopf-lax-is-viscosity-solution.md): the conjugate of $|p|^2/2$ is $|v|^2/2$ by completing the square. Smooth periodic $g$ is bounded and Lipschitz, so the formula applies. At any $t>0$ the minimized expression tends to infinity as $|y|\to\infty$ and hence has a minimizer. Compactness of the cell and of the unit sphere gives a minimizing pair for $v^{\mathsf T}D^2g(y)v$. If $m\ge0$, the restriction of $g$ to any line would be convex and bounded, hence constant (a nonzero secant slope forces unbounded growth at one end). This contradicts nonconstancy. For $t<T$ the Hessian in $y$ of the minimized expression is at least $(1/t+m)I>0$. Strict convexity therefore makes its critical point, characterized by $F_t(y)=x$, unique.
- [Implicit function theorem](../../real-functions/multivariable-calculus/implicit-function-theorem.md): the Jacobian $I+tD^2g(y)$ is invertible for $0\le t<T$. Thus the unique label $y=y(x,t)$ is smooth, including a local extension at $t=0$ with $y(x,0)=x$. Translating $x$ by a lattice vector translates its label by the same vector. At the stationary point the value is $g(y)+t|\nabla g(y)|^2/2$, which is smooth up to time zero and periodic in $x$. For positive times the derivatives of the minimizing expression through $y$ vanish by stationarity; its explicit derivatives give $\nabla_x U=(x-y)/t=\nabla g(y)$ and $U_t=-|\nabla g(y)|^2/2$. Differentiating the gradient at fixed $t$ gives the Hessian formula. To see no other periodic classical branch extends further, let $w$ be any periodic $C^2$ solution with initial value $g$. Along $X^\prime=\nabla w(X,t)$ the gradient is constant, since differentiating the PDE gives $\nabla w_t+D^2w\nabla w=0$. On each compact time strip of classical existence, periodicity bounds the velocity and its spatial derivative uniformly. The [Picard–Lindelöf theorem with an explicit existence interval](../../ordinary-differential-equations/picard-iteration/picard-lindelof-theorem.md) therefore gives unique trajectories, which can be continued across the strip using a uniform local time step. Starting from $y$ they therefore equal $F_t(y)$ and $d w(X(t),t)/dt=|\nabla g(y)|^2/2$. This forces $w=U$ before $T$. For a minimizing pair $(y_*,v)$ the Hessian eigenvalue equals $m/(1+tm)=-1/(T-t)$. The trajectory converges to the finite point $F_T(y_*)$, contradicting continuity of a Hessian there for any classical extension.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=328), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §10.5.1, (10.5.8), printed p. 318, for the Hamilton–Jacobi equation of the endpoint action, and Example 10.5.1, (10.5.12), printed p. 319, for the mechanical Hamiltonian, specialized here to the identity inverse mass matrix and zero potential. The periodic initial-value problem, its classical lifespan, and the Hessian blow-up formula are deductions here, not results attributed to the example.
