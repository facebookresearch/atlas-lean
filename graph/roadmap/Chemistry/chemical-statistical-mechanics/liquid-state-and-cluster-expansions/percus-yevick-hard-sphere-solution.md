# Wertheim-Thiele Exact Solution of the Percus-Yevick Equation for Hard Spheres

The Ornstein-Zernike equation with the Percus-Yevick closure for hard spheres has an explicit cubic direct correlation function inside the core, and its compressibility route gives the equation of state $\beta p/\rho=(1+\eta+\eta^2)/(1-\eta)^3$.

Let $\sigma>0$ be the sphere diameter, $\rho>0$ the number density in $\mathbb{R}^3$, $\beta=1/(k_BT)>0$, and $\eta=\pi\rho\sigma^3/6$ the packing fraction, with $0<\eta<1$. The pair potential is $\phi(r)=+\infty$ for $0\le r<\sigma$ and $\phi(r)=0$ for $r\ge\sigma$. Radial functions $h$ (total correlation) and $c$ (direct correlation) are required to satisfy the Ornstein-Zernike equation

$$
h(r)=c(r)+\rho\int_{\mathbb{R}^3}c(|\mathbf{r}-\mathbf{r}'|)\,h(r')\,d\mathbf{r}',
$$

together with the Percus-Yevick closure for hard spheres, namely $h(r)=-1$ for $0\le r<\sigma$ and $c(r)=0$ for $r>\sigma$. Put $x=r/\sigma$ and

$$
\lambda_1=\frac{(1+2\eta)^2}{(1-\eta)^4},\qquad \lambda_2=-\frac{(1+\eta/2)^2}{(1-\eta)^4}.
$$

**Theorem.** For every $0<\eta<1$ this system has a solution with $h$ bounded and integrable and with

$$
c(r)=-\lambda_1-6\eta\lambda_2\,x-\tfrac12\eta\lambda_1\,x^3\quad(0\le x<1),\qquad c(r)=0\quad(x>1).
$$

For this solution $1-\rho\hat c(0)=\lambda_1$, where $\hat c(0)=\int_{\mathbb{R}^3}c(r)\,d\mathbf{r}$. Defining the compressibility-route pressure by $\beta\,\partial p/\partial\rho=1-\rho\hat c(0)$ with $p\to0$ as $\rho\to0$ at fixed $\sigma$ and $\beta$, one obtains for all $0<\eta<1$

$$
\frac{\beta p}{\rho}=\frac{1+\eta+\eta^2}{(1-\eta)^3}.
$$

## Context

This was the first nontrivial three-dimensional liquid-state integral equation solved in closed form, and the resulting equation of state underlies the Carnahan-Starling formula and fundamental measure theory. It is the benchmark against which hard-sphere simulations and later closures are compared.

## Depends on

None.

## Proof depends on

None.

## Expansion

Laplace-transform the function $r\,g(r)$ (or use Baxter's factor function $Q(r)=\tfrac12 a(r^2-\sigma^2)+b\sigma(r-\sigma)$ on $[0,\sigma]$) to reduce the closed system to finitely many algebraic conditions fixed by the core condition $h=-1$ inside $\sigma$. Solving the two linear conditions gives $a=(1+2\eta)/(1-\eta)^2$, $b=-3\eta/(2(1-\eta)^2)$, and the cubic $c$ follows from $rc(r)=-Q'(r)+2\pi\rho\int_r^\sigma Q'(t)Q(t-r)\,dt$. A direct integration gives $1-\rho\hat c(0)=a^2=\lambda_1$, and integrating $\lambda_1$ in $\rho$ yields the stated pressure. Prerequisites include radial Fourier and Laplace transforms on $\mathbb{R}^3$, existence of a bounded integrable $h$ from the factorization, and the elementary polynomial identities.

## Sources

- [M. S. Wertheim, Exact solution of the Percus-Yevick integral equation for hard spheres, Phys. Rev. Lett. 10 (1963) 321-323](https://doi.org/10.1103/PhysRevLett.10.321)
- [E. Thiele, Equation of state for hard spheres, J. Chem. Phys. 39 (1963) 474-479](https://doi.org/10.1063/1.1734272)
