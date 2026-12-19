# Schnakenberg Minimal Limit-Cycle Network Theorem

The Schnakenberg mass-action oscillator has a unique positive equilibrium that loses stability exactly when $b-a>(a+b)^3$, and it then has a periodic orbit in the open positive quadrant.

The reaction network $X \rightleftharpoons A$, $B \to Y$, $2X + Y \to 3X$, with the external species $A$ and $B$ held at constant concentration, has dimensionless mass-action kinetics

$$
u' = a - u + u^2 v, \qquad v' = b - u^2 v,
$$

for the concentrations $u,v \ge 0$ of $X$ and $Y$, with constants $a>0$ and $b>0$.

(i) Equilibrium. The system has exactly one equilibrium in $[0,\infty)^2$, namely $(u^*,v^*) = (a+b,\ b/(a+b)^2)$. Its Jacobian has determinant $(a+b)^2>0$ and trace

$$
\operatorname{tr} J = \frac{b-a}{a+b} - (a+b)^2 .
$$

(ii) Stability and Hopf condition. The equilibrium is asymptotically stable if $b - a < (a+b)^3$ and a repeller (both eigenvalues with positive real part) if $b - a > (a+b)^3$. On the curve $b - a = (a+b)^3$ the eigenvalues are $\pm i(a+b)$, and at every point of this curve with $a \ne 1/(3\sqrt3)$ they cross the imaginary axis with nonzero speed as $b$ varies with $a$ fixed, so a Hopf bifurcation occurs there whenever the first Lyapunov coefficient is nonzero.

(iii) Periodic orbit. For all $a,b>0$ the polygon with vertices $(u_0,0)$, $(C,0)$, $(C-V,V)$, $(u_0,V)$ is positively invariant whenever $0<u_0<a$, $V>b/u_0^2$ and $C>V+a+b$, and it contains the equilibrium once $u_0<a+b$ and $V>v^*$. Consequently, if $b-a > (a+b)^3$, the Poincaré–Bendixson theorem yields at least one nonconstant periodic orbit in the open positive quadrant surrounding the equilibrium.

## Context

Schnakenberg sought the simplest mass-action networks able to oscillate and argued that two-species systems need at least three reactions, one of them trimolecular; this network realizes that minimum. Its kinetics are also a standard model of Turing patterns.

## Depends on

None.

## Proof depends on

None.

## Expansion

Equilibria satisfy $u^2v = b$ and $a - u + b = 0$, giving (i), and a direct computation of the Jacobian gives the trace and determinant. Since the determinant is positive, the sign of the trace decides stability, and the trace vanishes exactly on $b-a=(a+b)^3$; the derivative of the trace in $b$ is $2a/(a+b)^2 - 2(a+b)$, which on the curve vanishes only at $b=2a$, $a = 1/(3\sqrt3)$. For (iii), check the vector field on each edge: $u'>0$ on $u=u_0$, $v'>0$ on $v=0$, $v'<0$ on the top edge, and $(u+v)' = a+b-u<0$ on the slanted edge. Since the only equilibrium is a repeller, the omega-limit set of any other trajectory in the polygon contains no equilibrium and is therefore a periodic orbit. Prerequisites are the planar Poincaré–Bendixson theorem, positive invariance of a convex polygon from inward-pointing conditions, and the Hopf bifurcation theorem with transversality.

## Sources

- [J. Schnakenberg, Simple chemical reaction systems with limit cycle behaviour, J. Theor. Biol. 81 (1979) 389–400](https://doi.org/10.1016/0022-5193%2879%2990042-0)
