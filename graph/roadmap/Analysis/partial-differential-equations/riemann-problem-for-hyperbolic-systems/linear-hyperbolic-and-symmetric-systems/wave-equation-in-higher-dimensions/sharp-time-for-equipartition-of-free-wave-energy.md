# Sharp time for exact equipartition of free wave energy in three dimensions

Let $u_{tt}=c^2\Delta u$ on $\mathbb R^3$, with $c>0$ and real initial displacement $g$ and velocity $h$ both smooth and compactly supported. Set $D=\operatorname{supp}g\cup\operatorname{supp}h$ and $d=\operatorname{diam}D$. The total kinetic and strain energies are

$$
 K(t)=\tfrac12\int_{\mathbb R^3} u_t(t,x)^2\,dx,\qquad V(t)=\tfrac{c^2}{2}\int_{\mathbb R^3}|\nabla u(t,x)|^2\,dx.
$$

They satisfy the doubled-time identity

$$
 2\big(K(t)-V(t)\big)=\int_{\mathbb R^3}\big[h(x)u_t(2t,x)-c^2\nabla g(x)\cdot\nabla u(2t,x)\big]\,dx.
$$

Consequently $K(t)=V(t)=(K(0)+V(0))/2$ whenever $2c|t|\ge d$. This is an exact equality, not a limit, and does not assume radial data. The time is sharp: for every $R>0$ there is **one fixed** smooth datum with $d=2R$ for which $K(t)\ne V(t)$ at positive times arbitrarily close to $R/c$ from below.

## Depends on

- [Classical wave Cauchy problem in Euclidean space](classical-wave-cauchy-problem.md): $u(0,x)=g(x)$ and $u_t(0,x)=h(x)$. Rescaling the time coordinate gives the speed-$c$ Cauchy problem from the unit-speed equation.
- [Wave Energy](../wave-energy.md): here the integrals of the kinetic and gradient parts of the wave energy density are taken over all space, not over a shrinking ball.
- [Diameter of a set](../../../../fixed-point-theory/browder-g-hde-kirk-fixed-point-theorem/metric-diameter.md): $d$ is the supremum of the pairwise distances in the joint support. If both data vanish, the solution and both energies are zero.

## Proof depends on

- [Kirchhoff’s formula for the three-dimensional wave equation](kirchhoff-formula.md): writing $M_r$ for the normalized spherical mean, the solution is $u(s,x)=\partial_s(sM_{cs}g(x))+sM_{cs}h(x)$. The means are smooth for smooth data, including at $s=0$ by their unit-sphere parametrization. On a bounded time interval the solution and its derivatives are supported in a common bounded set by the sphere formula. The same holds for a time reflection of the solution.
- [Green's first identity](../../../../potential-theory/green-s-identities-and-green-s-functions/first-green-identity.md): fix $t\in\mathbb R$ and put $v(s,x)=u(2t-s,x)$, another solution of the same wave equation. The mixed energy $B(s)=\int(u_s v_s+c^2\nabla u\cdot\nabla v)\,dx$ is constant. Differentiation under the integral and the two wave equations give $B^\prime(s)=c^2\int\nabla\cdot(v_s\nabla u+u_s\nabla v)\,dx=0$: integrate on a ball containing the supports in its interior for all $s$ between $0$ and $t$. The same calculation with $v=u$ gives conservation of $K+V$. At $s=t$, $v=u$ and $v_s=-u_t(t,\cdot)$, so $B(t)=-2(K(t)-V(t))$. At $s=0$, $B(0)=\int[-h u_t(2t,\cdot)+c^2\nabla g\cdot\nabla u(2t,\cdot)]$. Equating them proves the identity for either sign of $t$.
- [Huygens’ principle for the free wave](huygens-principle-for-the-free-wave.md): when $2c|t|>d$, every sphere centered at $x\in D$ with radius $2c|t|$ misses $D$. This remains true for centers near $D$ and times near $2t$: the distance from such a center to any $y\in D$ is at most $d+\operatorname{dist}(x,D)$, strictly less than the nearby wave radius if the neighborhoods are sufficiently small. The spherical means and their time derivatives in Kirchhoff’s formula thus vanish on a spacetime neighborhood of $\{2t\}\times D$. Both $u_t(2t,\cdot)$ and $\nabla u(2t,\cdot)$ vanish there, killing the doubled-time pairing. The energies are continuous by smoothness and the common support bound on compact time intervals; passing to the limit from $2c|t|>d$ proves equality also at the threshold.
- [Standard Friedrichs mollifier on Euclidean space](../../../../function-spaces/sobolev-spaces-and-variational-foundations/standard-mollifier-on-euclidean-space.md): for sharpness take $g=0$ and a single smooth bump $h$ positive on $|x|<R$ and zero on $|x|\ge R$, for example the rescaled standard mollifier. Its support is the closed ball. Let $J(s)=\int h(x)u(s,x)\,dx$. It is differentiable, and $J(s)=0$ for $s>2R/c$ by the sphere formula, hence also at $s=2R/c$ by continuity.
- [Spherical mean](spherical-mean.md): for every $0<s<2R/c$, the velocity formula gives $u(s,x)=sM_{cs}h(x)\ge0$. Fix a unit vector $e$. At $x=-cs e/2$ both $x$ and $x+cs e$ are interior to the ball. The two factors $h(x)$ and $h(x+cs\omega)$ remain positive on a product of a neighborhood of this $x$ and a spherical cap about $e$. Those sets have positive volume and area, respectively, so $J(s)>0$.
- [Mean value theorem for real functions](../../../../real-functions/differential-calculus/mean-value-theorem.md): given any $s_0\in(0,2R/c)$, the mean value theorem between $s_0$ and $2R/c$ gives some $s\in(s_0,2R/c)$ with $J^\prime(s)<0$. Since $g=0$, the doubled-time formula says $2(K(s/2)-V(s/2))=J^\prime(s)$. Taking $s_0$ arbitrarily close to $2R/c$ gives failures arbitrarily close to the claimed time for this same fixed bump.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=293), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §9.1.2, (9.1.10), printed p. 283, for propagation on spheres, and §9.2.1, (9.2.2), printed p. 289, for the local energy conservation law. The reflected mixed-energy identity, exact half-diameter equipartition time, and sharpness for one fixed datum are deductions here.
