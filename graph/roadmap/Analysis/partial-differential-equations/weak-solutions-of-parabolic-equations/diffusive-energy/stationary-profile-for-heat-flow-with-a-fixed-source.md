# Stationary profile for heat flow with a fixed source

On an interval $[0,L]$ with $L>0$, let $u_t=k u_{xx}+f(x)$ with constant $k>0$, a continuous real source $f$, and fixed temperatures $u(0,t)=a$, $u(L,t)=b$. Consider a classical solution for positive time with continuous, compatible initial temperature $g$. Its stationary profile is

$$v(x)=a(1-x/L)+b x/L+\frac1k\int_0^L\min(x,y)\left(1-\frac{\max(x,y)}L\right)f(y)\,dy.$$

It satisfies $-kv''=f$ with the prescribed endpoint values. As $t\to\infty$ the temperature approaches $v$ at the Dirichlet decay rate:

$$\sup_{0\le x\le L}|u(x,t)-v(x)|=O\!\left(e^{-k(\pi/L)^2t}\right).$$

## Depends on

- [Space-time cylinder](../cylinder.md): the spatial interval is fixed as time varies.
- [Classical time derivative](../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md): the time derivative in the evolution equation is classical.
- [Green's kernel of the Dirichlet Laplacian on $[0, 1]$](../../../ordinary-differential-equations/green-s-operator-of-the-dirichlet-laplacian-on-0/greens-kernel.md): rescaling the unit-interval inverse of the negative second derivative to length $L$ and dividing by $k$ gives the integral term; the affine term fits the two boundary temperatures.

## Proof depends on

- [The sine Hilbert basis of $L^2([0, 1])$](../../../ordinary-differential-equations/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md): after subtracting $v$, both the source and the endpoint values are zero. Expand the residual initial temperature $g-v$ in the Dirichlet sine basis rescaled to $[0,L]$.
- [Second derivative of a Dirichlet sine eigenfunction](../../../ordinary-differential-equations/green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-sine-iterated-deriv-two.md): the $n$th sine coefficient evolves by a scalar equation with decay exponent $k(n\pi/L)^2$. For each $t_0>0$, factoring out the first exponential leaves a uniformly bounded sum for $t\ge t_0$: the initial coefficients are bounded and $\sum_{n\ge1}\exp[-k(n^2-1)(\pi/L)^2t_0]<\infty$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=221), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.1.1–§6.1.2, pp. 209–211: separated Dirichlet modes (6.1.5)–(6.1.10); stationary equation and endpoint data (6.1.12)–(6.1.16); Green kernel (6.1.19) and stabilization (6.1.20). The profile uses the kernel on both sides of the observation point.
