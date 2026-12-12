# Hastings–Murray existence theorem for periodic oscillations in the Oregonator

The Field–Noyes (Oregonator) model of the Belousov–Zhabotinsky reaction has a nonconstant periodic solution in the positive octant for all sufficiently small $q$, whenever its unique positive steady state has one stable and two unstable directions.

The dimensionless Field–Noyes model, with parameters $s,w,f>0$ and $0<q<1$, is

$$\dot x=s\,(y-xy+x-qx^2),\qquad\dot y=\frac1s\,(fz-y-xy),\qquad\dot z=w\,(x-z),$$

where $x,y,z$ are scaled concentrations of $\mathrm{HBrO_2}$, $\mathrm{Br^-}$ and the oxidized catalyst. Basic facts: the box

$$B=[1,q^{-1}]\times\Bigl[\frac{fq}{1+q},\frac{f}{2q}\Bigr]\times[1,q^{-1}]$$

is positively invariant, and the only equilibrium in $(0,\infty)^3$ is $p=(x^*,y^*,x^*)$ with $y^*=fx^*/(1+x^*)$ and $x^*$ the positive root of $qx^2+(f+q-1)x-(1+f)=0$; it lies in $B$.

*Theorem.* For all $s,w,f>0$ there exists $q_0(s,w,f)\in(0,1)$ such that for every $q\in(0,q_0(s,w,f))$ the following holds: if the Jacobian of the system at $p$ has one negative real eigenvalue and two eigenvalues with positive real part, then the system has a nonconstant periodic solution contained in $B$.

## Context

Graduate chemical kinetics and dynamical systems. The Oregonator is the classical three-variable reduction of the Field–Körös–Noyes mechanism; this result was the first rigorous proof that it oscillates, complementing numerical simulations. Uniqueness and stability of the periodic orbit are not part of the conclusion.

## Depends on

None.

## Proof depends on

None.

## Expansion

Invariance of $B$: on $x=1$, $\dot x=s(1-q)>0$; on $x=q^{-1}$, $\dot x=sy(1-q^{-1})<0$; on $z=1$ and $z=q^{-1}$ the sign of $x-z$ points inward; on $y=fq/(1+q)$, $fz-y(1+x)\ge f-y(1+q^{-1})=0$ with strict inequality off a corner, and on $y=f/(2q)$, $fz-y(1+x)\le f/q-2y=0$, with the same caveat; a standard perturbation of the faces gives strict inward flow. Equilibria satisfy $z=x$, $y=fx/(1+x)$ and $f(1-x)+(1+x)(1-qx)=0$, which is the quadratic. Hastings and Murray remove a neighborhood of the one-dimensional stable manifold of $p$, obtain a solid torus mapped into itself by a return map built from the slow–fast structure for small $q$, and apply a fixed-point argument to that map. Missing prerequisites: stable manifold theorem for hyperbolic equilibria, Poincaré return maps on cross-sections, and Brouwer's fixed-point theorem.

## Sources

- S. P. Hastings and J. D. Murray, *The existence of oscillatory solutions in the Field–Noyes model for the Belousov–Zhabotinskii reaction*, SIAM Journal on Applied Mathematics 28 (1975), no. 3, 678–688, doi:10.1137/0128057.
