# Reflected heat kernels for three interval boundary pairs

Consider $u_t=k u_{xx}$ on $0<x<L$, $t>0$, with $k,L>0$ and homogeneous boundary conditions. Assign each endpoint a sign: $-1$ for Dirichlet (zero value) and $+1$ for Neumann (zero spatial derivative). Write $s_0,s_L$ for the left and right signs, so that the Dirichlet–Dirichlet, Neumann–Neumann and Dirichlet–Neumann problems (Dirichlet at $0$, Neumann at $L$) have $(s_0,s_L)=(-1,-1)$, $(+1,+1)$ and $(-1,+1)$ respectively. Let $g$ be real and continuous on $[0,L]$, with $g(0)=0$ if $s_0=-1$ and $g(L)=0$ if $s_L=-1$. For each of these problems, $x\in[0,L]$ and $t>0$, set

$$u(x,t)=\int_0^L K_t(x,y)g(y)\,dy,$$

$$K_t(x,y)=\sum_{n\in\mathbb Z}(s_0s_L)^n\bigl[G_t(x-y-2nL)+s_0G_t(x+y-2nL)\bigr],\qquad G_t(v)=\frac{e^{-v^2/(4kt)}}{\sqrt{4\pi kt}},$$

where for each $t>0$ the series converges absolutely and uniformly in $x,y\in[0,L]$. Then $u$ is a solution with initial value $g$ in the following sense. It is the restriction to $[0,L]\times(0,\infty)$ of a function $w$ on $\mathbb R\times(0,\infty)$ whose partial derivatives $w_t$, $w_x$ and $w_{xx}$ exist and are continuous, with $w_t=kw_{xx}$. For every $t>0$, $w(0,t)=0$ if $s_0=-1$ and $w_x(0,t)=0$ if $s_0=+1$; likewise $w(L,t)=0$ if $s_L=-1$ and $w_x(L,t)=0$ if $s_L=+1$. Finally, $u$ extends continuously to $[0,L]\times[0,\infty)$ with value $g(x)$ at $(x,0)$. The two equal-sign problems have no alternating sign between successive translates. In the mixed problem each translation by $2L$ reverses the sign.

## Depends on

- [Gaussian solution of the diffusion equation on the line](../fick-diffusion/gauss.md)
- [Classical time derivative](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)

## Proof depends on

- [The reflected extension of data on an interval](reflected-extension-of-interval-data.md), for the data $H$ on the line
- [The method of images on an interval](method-of-images-on-an-interval.md), for $u$ as the restriction of the line solution $w$
- [Heat solutions on the line with odd or even data](symmetric-heat-solutions-on-the-line.md), for the boundary conditions
- [The time-scaled heat solution is smooth at positive times](../joint-positive-time-smoothness-of-heat-evolution/heat-solution-cont-diff-on-scaled.md), for the continuous partial derivatives of $w$
- [Time derivative of the time-scaled heat solution](heat-solution-has-deriv-at-time-scaled.md), for $w_t=kw_{xx}$
- [The heat solution at positive times](heat-solution-of-pos.md)

For the initial value the proof uses the joint continuity of the heat evolution up to time zero for continuous data of exponential growth, which main states in Lean without a page as `MathlibExt.Analysis.PDE.HeatKernel.heatSolution_continuous_of_exp_growth` (module `MathlibExt.Analysis.PDE.HeatKernelContinuity`); bounded data have exponential growth.

## Expansion

The steps of the proof have pages, listed above. A good expansion adds definition pages for the homogeneous Dirichlet and Neumann conditions at an endpoint of an interval for a solution of $u_t=ku_{xx}$, which the statement spells out.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=132), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), for the setting and conventions: the heat equation on $0<x<L$ with Dirichlet–Dirichlet, Neumann–Neumann and mixed Dirichlet–Neumann walls, Chapter 3, Problem 5(a–c), printed p. 122, and the line Gaussian $G_t$ of diffusivity $k$, (1)–(3) on p. 120. H. S. Carslaw, *Introduction to the Mathematical Theory of the Conduction of Heat in Solids*, 2nd ed., Macmillan, 1921, §75 II, (1), pp. 158–159, gives the difference of the two periodic Gaussian image sums when both endpoints are held at zero. The two-Neumann and mixed-wall formulas and the stated convergence, extension regularity, boundary conditions and continuous initial trace are derived here.
