# Local instability from negative Liénard dissipation

Let $f\in C^1(\mathbb R)$ satisfy $f(0)=0$. If $uf(u)<0$ whenever $0<|u|<r$ for some $r>0$, the origin is an unstable equilibrium of $\dot x=y-f(x)$, $\dot y=-x$. Thus some neighbourhood of the origin is left in forward time by trajectories starting arbitrarily close to the origin.

## Depends on

- [Planar Liénard system with linear restoring term](planar-lienard-system.md)
- [Is Stable](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-stable.md)
- [Forward solution of an autonomous ODE](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/is-forward-solution.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)

## Proof depends on

- [Quadratic energy balance in the Liénard plane](quadratic-energy-balance.md)
- [A function nonincreasing along an orbit is constant on its ω-limit set](../exists-forall-eq-of-mem-omega-limit.md): apply the constant-energy argument to a hypothetically confined forward orbit, with the sign of the energy reversed.

## Expansion

- Prove that $W(x,y) = (x^2+y^2)/2$ is nondecreasing along every solution while it stays in the strip $|x| < r$ (Teschl, 2012, §7.2, remark after the proof of Theorem 7.5, with (7.27)).
- Prove that no solution starting at a point other than $(0,0)$ stays in the disc of radius $r$ about the origin for all $t \ge 0$ (not covered in Teschl, 2012, §7.2, remark after the proof of Theorem 7.5).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=227), AMS Graduate Studies in Mathematics 140, author's preliminary version, §7.2, p. 216, observation immediately after the proof of Theorem 7.5; §6.5, p. 198, definition preceding (6.26).
