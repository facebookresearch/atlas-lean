# The shooting phase is continuous in the parameter

Let $a<b$, let $p\in C^1[a,b]$ and $q,r\in C[a,b]$ be real with $p,r>0$, and fix an angle $\alpha\in[0,\pi)$. Let $\theta_a(\lambda,\cdot)$ be the [left-normalized shooting phase](left-normalized-shooting-phase.md) for the parameter $\lambda$. Then $(\lambda,x)\mapsto\theta_a(\lambda,x)$ is a continuous function on $\mathbb R\times[a,b]$.

This concerns the phase with the fixed initial value $\theta_a(\lambda,a)=\alpha$, not an angle that is reduced modulo $2\pi$ at each point.

## Depends on

- [Left-normalized Prüfer shooting phase](left-normalized-shooting-phase.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Joint continuity of the solution operator](../../../../ordinary-differential-equations/dependence-on-initial-data/continuous-on-linear-solution-operator.md): the state $(u_a,pu_a')$ solves a linear system whose coefficients are jointly continuous in $(\lambda,x)$, with a fixed value at $a$.
- [Differential equations for the Prüfer phase and radius](phase-and-radius-differential-equations.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=180), AMS Graduate Studies in Mathematics 140, §5.3, Lemma 5.7, p. 153, for the dependence of the solution state on the parameter; §5.5, pp. 168–169, where the phase at a fixed point is followed as the parameter varies.
