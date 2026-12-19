# Global convergence with nonnegative Liénard dissipation

For $f\in C^1(\mathbb R)$ with $f(0)=0$, consider the equation $\dot x=y-f(x)$, $\dot y=-x$. Assume that

$$
u f(u)\ge0\quad(u\in\mathbb R),\qquad u f(u)>0\quad(0<|u|<r)
$$

for some $r>0$. For each initial point in $\mathbb R^2$, the solution exists for every $t\ge 0$ and tends to $(0,0)$ as $t\to+\infty$.

## Depends on

- [Planar Liénard system with linear restoring term](planar-lienard-system.md)
- [The Euclidean plane](../../../low-dimensional-dynamics/poincar-bendixson-theorem/plane.md)
- [Forward solution of an autonomous ODE](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/is-forward-solution.md)

## Proof depends on

- [Quadratic energy balance in the Liénard plane](quadratic-energy-balance.md)
- [Forward invariance of compact sublevel sets and LaSalle's principle for differential equations](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/forward-invariance-of-compact-sublevel-sets-and-lasalle-s-principle.md): the sublevel disc through the initial point confines the solution and gives existence for all forward times.
- [LaSalle's invariance principle](../lasalle.md)

## Expansion

Attach the exclusion of nonzero constant-energy orbits under the sign assumptions in Teschl, §7.2, Theorem 7.5, p. 216.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=227), AMS Graduate Studies in Mathematics 140, author's preliminary version, §7.2, p. 216, Theorem 7.5 following (7.26)–(7.27); the proof invokes §6.6, Theorem 6.14, p. 202.
