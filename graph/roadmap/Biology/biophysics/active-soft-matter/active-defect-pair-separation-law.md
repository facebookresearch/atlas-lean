# Separation law for an active disclination pair

Let $t_0\in\mathbb R$ and let $x_+,x_-:I\to\mathbb R$ be the continuously differentiable positions on a line of the $+1/2$ and $-1/2$ disclinations, respectively, on an interval $I=[t_0,T)$ with $t_0<T\leq+\infty$. Derivatives at $t_0$ are right derivatives. Let $x=x_+-x_->0$ on $I$ and $x_0=x(t_0)$. In the one-dimensional pair model, $K>0$ sets the magnitude $K/x$ of the attraction on each defect, $\mu>0$ is their common constant drag coefficient, and $u\in\mathbb R$ is the prescribed constant active advection velocity of the positive defect along the line. The negative defect has no active advection. Assume $\mu(\dot x_+-u)=-K/x$ and $\mu\dot x_-=K/x$ on $I$, where dots denote time derivatives. Set $b=2K/\mu$. Then the separation satisfies $\dot x=u-b/x$ and extends uniquely to a maximal forward solution with positive separation.

For $u>0$, set $x_*=b/u$. The rate $\dot x$ is positive for $x>x_*$, zero for $x=x_*$, and negative for $0<x<x_*$. If $x_0>x_*$, the maximal solution exists for all $t\geq t_0$ and increases strictly to $+\infty$. If $x_0=x_*$, it is constant for all $t\geq t_0$. If $0<x_0<x_*$, or if $u\leq0$, it decreases strictly to zero at a finite right endpoint $t_a$, the annihilation time in this model.

For $u\ne0$ and $ux_0\ne b$, the positive trajectory is determined by

$$
x(t)=x_0+u(t-t_0)-\frac{b}{u}\log\!\left(\frac{x(t)-b/u}{x_0-b/u}\right),
$$

where $\log$ is the natural logarithm and the ratio is positive along the trajectory. In the annihilating regime with $u\ne0$, the elapsed time is

$$
t_a-t_0=-\frac{x_0}{u}-\frac{b}{u^2}\log\!\left(1-\frac{ux_0}{b}\right).
$$

For $u=0$, the positive trajectory satisfies $x(t)^2=x_0^2-2b(t-t_0)$, and the elapsed time is $t_a-t_0=x_0^2/(2b)=\mu x_0^2/(4K)$, also the limit of the nonzero-$u$ formula as $u\to0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- L. Giomi, M. J. Bowick, X. Ma, and M. C. Marchetti, "Defect Annihilation and Proliferation in Active Nematics", Physical Review Letters 110 (2013), 228101, doi:10.1103/PhysRevLett.110.228101; arXiv:1303.4720v2, p. 4, Eqs. (3)–(4) and the annihilation-time formula and passive case immediately following Eq. (4).
