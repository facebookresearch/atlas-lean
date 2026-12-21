# Local stability from positive Liénard dissipation

Consider the planar Liénard system $\dot x=y-f(x)$, $\dot y=-x$ with $f\in C^1(\mathbb R)$ and $f(0)=0$. Suppose there is $r>0$ such that $u f(u)>0$ for every $u$ with $0<|u|<r$. The equilibrium $(0,0)$ is Lyapunov stable: for every $\varepsilon>0$, some $\delta>0$ ensures that trajectories starting within distance $\delta$ of the origin remain within distance $\varepsilon$ for all forward time.

## Depends on

- [Planar Liénard system with linear restoring term](planar-lienard-system.md)
- [Is Stable](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-stable.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Forward solution of an autonomous ODE](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/is-forward-solution.md)

## Proof depends on

- [Quadratic energy balance in the Liénard plane](quadratic-energy-balance.md)
- [Lyapunov's direct method and Lyapunov's instability theorem](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/lyapunov-s-direct-method-and-lyapunov-s-instability-theorem.md): the stability implication with nonpositive orbital derivative.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=227), AMS Graduate Studies in Mathematics 140, author's preliminary version, §7.2, p. 216, observation between (7.27) and Theorem 7.5; §6.5, p. 198, definition preceding (6.26); §6.6, Theorem 6.13, p. 201 (Lyapunov stability criterion).
