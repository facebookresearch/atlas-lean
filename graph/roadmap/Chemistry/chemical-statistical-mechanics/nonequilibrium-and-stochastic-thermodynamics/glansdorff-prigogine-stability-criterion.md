# Glansdorff-Prigogine Excess Entropy Stability Criterion

Near a steady state of a reaction-type balance system with concave entropy, half the time derivative of the second entropy variation equals the excess entropy production, so nonnegative excess entropy production gives linear Lyapunov stability and positive definiteness gives local asymptotic stability.

Let $U\subseteq\mathbb{R}^{n}$ be open, $N\in\mathbb{R}^{n\times m}$ a stoichiometric (balance) matrix, $J:U\to\mathbb{R}^{m}$ a $C^{1}$ flux map, and consider $\dot x=NJ(x)$. Let $S:U\to\mathbb{R}$ be $C^{2}$, define the thermodynamic forces $X(x)=N^{\mathsf T}\nabla S(x)\in\mathbb{R}^{m}$, and let $x^{*}\in U$ be a steady state, $NJ(x^{*})=0$, at which the Hessian $H=D^{2}S(x^{*})$ is negative definite (local thermodynamic stability). For a perturbation $\delta x\in\mathbb{R}^{n}$ set $\delta J=DJ(x^{*})\delta x$, $\delta X=N^{\mathsf T}H\delta x$, the second variation $\delta^{2}S=\delta x^{\mathsf T}H\delta x$, and the excess entropy production $P(\delta x)=\delta J\cdot\delta X$. Then:

1. Along every solution of the linearized system $\dot{\delta x}=NDJ(x^{*})\delta x$,

    $$
    \frac{d}{dt}\Big(\frac12\,\delta^{2}S\Big)=P(\delta x).
    $$

2. If $P(\delta x)\ge0$ for all $\delta x$, the origin is Lyapunov stable for the linearized system.

3. If $P(\delta x)>0$ for all $\delta x\ne0$, then $x^{*}$ is locally exponentially stable for $\dot x=NJ(x)$.

## Context

The criterion provides the classical thermodynamic test for stability of nonequilibrium steady states in chemical kinetics and transport, using the concavity of entropy as a Lyapunov function and the sign of excess entropy production as the stability condition.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part 1 is the computation $\frac{d}{dt}\frac12\delta x^{\mathsf T}H\delta x=\delta x^{\mathsf T}HNDJ(x^{*})\delta x=(N^{\mathsf T}H\delta x)\cdot(DJ(x^{*})\delta x)$, using symmetry of $H$. For part 2, $V(\delta x)=-\frac12\delta^{2}S$ is a positive definite quadratic form that is nonincreasing along linearized solutions, so linearized trajectories stay in sublevel ellipsoids. For part 3, positive definiteness of $P$ makes $V$ a strict quadratic Lyapunov function for the linearization, so its Jacobian is Hurwitz, and Lyapunov's indirect method gives local exponential stability of the nonlinear system. Key sub-lemmas: the quadratic Lyapunov theorem for linear systems, the fact that a strict quadratic Lyapunov function implies a Hurwitz matrix, and Lyapunov's linearization theorem. The original criterion concerns continuous media with local equilibrium; this page records its finite-dimensional balance-system form.

## Sources

- [P. Glansdorff and I. Prigogine, On a general evolution criterion in macroscopic physics, Physica 30 (1964) 351-374](https://doi.org/10.1016/0031-8914%2864%2990009-6)
