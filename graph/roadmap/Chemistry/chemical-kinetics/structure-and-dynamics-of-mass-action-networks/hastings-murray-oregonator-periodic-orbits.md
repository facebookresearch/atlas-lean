# Hastings–Murray existence theorem for periodic oscillations in the Oregonator

The Field–Noyes (Oregonator) model of the Belousov–Zhabotinsky reaction has oscillatory solutions of finite amplitude and at least one nonconstant periodic solution, for the parameter values specified by Hastings and Murray.

The dimensionless Field–Noyes model, with parameters $s,w,f>0$ and $0<q<1$, is

$$\dot x=s\,(y-xy+x-qx^2),\qquad\dot y=\frac1s\,(fz-y-xy),\qquad\dot z=w\,(x-z),$$

where $x,y,z$ are scaled concentrations of $\mathrm{HBrO_2}$, $\mathrm{Br^-}$ and the oxidized catalyst. The only equilibrium in $(0,\infty)^3$ is $p=(x^*,y^*,x^*)$ with $y^*=fx^*/(1+x^*)$ and $x^*$ the positive root of $qx^2+(f+q-1)x-(1+f)=0$.

*Theorem.* For the parameter values specified by Hastings and Murray, the solutions of the model are oscillatory and of finite amplitude, and the model has at least one nonconstant periodic solution in the positive octant.

## Context

Graduate chemical kinetics and dynamical systems. The Oregonator is the classical three-variable reduction of the Field–Körös–Noyes mechanism; this result is a rigorous proof that it oscillates, complementing numerical simulations. Uniqueness and stability of the periodic orbit are not part of the conclusion.

## Depends on

None.

## Proof depends on

None.

## Expansion

Equilibria satisfy $z=x$, $y=fx/(1+x)$ and $f(1-x)+(1+x)(1-qx)=0$, which is the quadratic above. Hastings and Murray confine the flow to a bounded positively invariant region, remove a neighborhood of the one-dimensional stable manifold of $p$, obtain a solid torus mapped into itself by a return map built from the slow–fast structure for small $q$, and apply a fixed-point argument to that map. A good expansion copies their exact parameter conditions and invariant region into the statement, and adds planned pages for the stable manifold theorem for hyperbolic equilibria, Poincaré return maps on cross-sections, and Brouwer's fixed-point theorem.

## Sources

- S. P. Hastings and J. D. Murray, *The existence of oscillatory solutions in the Field–Noyes model for the Belousov–Zhabotinskii reaction*, SIAM Journal on Applied Mathematics 28 (1975), no. 3, 678–688, doi:10.1137/0128057.
