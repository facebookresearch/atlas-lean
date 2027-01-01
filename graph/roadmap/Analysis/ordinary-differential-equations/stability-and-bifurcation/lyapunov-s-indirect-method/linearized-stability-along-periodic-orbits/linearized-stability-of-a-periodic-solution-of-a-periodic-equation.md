# Linearized stability of a periodic solution of a periodic equation

Let $N\ge1$ and $T>0$, let $U\subseteq\mathbb R^N$ be open, and let $f:\mathbb R\times U\to\mathbb R^N$ be continuous, $T$-periodic in $t$, and continuously differentiable in $x\in U$ with $D_xf$ continuous on $\mathbb R\times U$. Let $x^0:\mathbb R\to U$ be a $T$-periodic solution of $\dot x=f(t,x)$, let $A(t)=D_xf(t,x^0(t))$, and let $M=\Pi(T,0)$ be the monodromy matrix at $0$ of the linearized system $\dot v=A(t)v$.

The solution $x^0$ is *stable* if for every $t_0\in\mathbb R$ and $\varepsilon>0$ there is $\delta>0$ such that every solution $x$ with $|x(t_0)-x^0(t_0)|<\delta$ exists for all $t\ge t_0$ and satisfies $|x(t)-x^0(t)|<\varepsilon$ there. It is *asymptotically stable* if it is stable and for every $t_0$ there is $\delta_0>0$ such that $|x(t_0)-x^0(t_0)|<\delta_0$ implies $x(t)-x^0(t)\to0$ as $t\to\infty$. It is *unstable* if it is not stable.

1. The map $G$ that sends the value of a solution at time $0$ to its value at time $T$ is defined in a neighbourhood of $x^0(0)$, has the fixed point $x^0(0)$, and is differentiable there with derivative $M$.
2. If every eigenvalue of $M$ has modulus less than $1$, then $x^0$ is asymptotically stable. More precisely, there are $C\ge1$, $\kappa>0$ and $\delta>0$ such that for every $t_0$ and every solution $x$ with $|x(t_0)-x^0(t_0)|<\delta$

    $$
    |x(t)-x^0(t)|\le Ce^{-\kappa(t-t_0)}|x(t_0)-x^0(t_0)|\qquad(t\ge t_0).
    $$

3. If some eigenvalue of $M$ has modulus greater than $1$, then $x^0$ is unstable.

## Depends on

- [Monodromy matrix, Floquet multipliers and Floquet exponents](../../../periodic-linear-systems-and-floquet-theory/monodromy-matrix-floquet-multipliers-and-floquet-exponents.md)
- [Classical solution of a first-order initial value problem](../../../existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/solution-of-a-first-order-initial-value-problem.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Stability of a fixed point from the spectral radius of the derivative](../../../../../Dynamics/smooth-dynamics/stability-of-equilibria/fixed-point-stability-from-the-spectral-radius-of-the-derivative.md), for the map $G$
- [Picard–Lindelöf theorem with an explicit existence interval](../../../existence-and-uniqueness-of-solutions/picard-iteration/picard-lindelof-theorem.md), for the existence and uniqueness of solutions, which define the map $G$ and its iterates
- [Solutions of locally Lipschitz ODEs that leave every compact set](../../../existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md), for the existence of nearby solutions up to time $T$
- [Gronwall inequality in integral form](../../../existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)
- [Variation of constants for time-varying linear systems](../../../linear-systems-and-fundamental-matrices/variation-of-parameters-time-varying.md), for the derivative of $G$
- [The Heine–Cantor theorem](../../../../../Topology/uniform-spaces/the-heine-cantor-theorem/continuity-on-a-compact-uniform-space-implies-un.md), for the modulus of continuity of $D_xf$ along $x^0$
- The mean value inequality for a function with a bounded derivative on a convex set (`Convex.norm_image_sub_le_of_norm_fderiv_le` in Mathlib)

## Expansion

Look for the statement in a textbook on ordinary differential equations and cite it with an exact locator. For an autonomous equation and a nonconstant periodic solution item 2 never applies, since $1$ is an eigenvalue of $M$ ([neutral direction of the time-period map](neutral-direction-of-the-time-period-map.md)); there one studies the [stability of the orbit as a set](stability-of-a-periodic-orbit-as-a-set.md).

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society, 2012, §3.6, for the linear periodic system, and Theorem 10.1, for fixed points: background.
- The statement in this form and its proof are derived here.
