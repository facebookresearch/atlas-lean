# Semidefinite LaSalle invariance principle

This page is about the long-time behaviour of solutions of an autonomous smooth system $\dot x = f(x)$. The system has a Lyapunov-type function that is only positive semidefinite relative to an equilibrium, not positive definite. The question is where solutions go when they start in a compact, forward-invariant sublevel set of that function.

**Setting.** Let $\dot x = f(x)$ with $f \in C^1(\mathbb{R}^n)$ and $f(x^\ast) = 0$, so $x^\ast$ is an equilibrium. A set is *forward invariant* when every solution that starts in it stays in it for all $t \ge 0$. A set is *invariant* when every solution that starts in it stays in it for all time. Let $V \in C^1(\mathbb{R}^n, \mathbb{R})$ satisfy, for some constant $c$:
1. the sublevel set $L_V(c) = \{ x : V(x) \le c \}$ is compact;
2. $V(x) \ge V(x^\ast)$ for all $x \in L_V(c)$ (positive *semi*definiteness relative to $x^\ast$; strict inequality off $x^\ast$ is not required);
3. $\dot V(x) = \nabla V(x) \cdot f(x) \le 0$ for all $x \in L_V(c)$;
4. $L_V(c)$ is forward invariant.

The statement $x(t) \to \Omega$ means that the distance from $x(t)$ to the set $\Omega$ tends to $0$ as $t \to \infty$.

**Theorem.** Let $M = \{ x \in L_V(c) : \dot V(x) = 0 \}$ and let $\Omega$ be the largest invariant set contained in $M$. Then every solution with $x(0) \in L_V(c)$ satisfies $x(t) \to \Omega$; in particular, if $\{x^\ast\}$ is the only invariant set in $M$, then $x(t) \to x^\ast$.

## Depends on

None.

## Proof depends on

- [LaSalle's invariance principle](../../../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/lasalle.md)

## Expansion

By condition 4 the compact set $L_V(c)$ is forward invariant, so each trajectory starting in it has a nonempty compact invariant $\omega$-limit set. $V$ is non-increasing and bounded below on $L_V(c)$, so it tends to a constant and is constant on the $\omega$-limit set, which therefore lies in $M$ and, being invariant, in $\Omega$; definiteness of $V$ was never used. The source infers forward invariance from condition 3 alone. That inference fails in general: for $n = 1$, $f(x) = x$, $x^\ast = 0$, $c = 0$ and $V(x) = \operatorname{dist}(x, [0,1])^2$, conditions 1–3 hold, but the solution from $x(0) = 1$ escapes. So the page states forward invariance as a hypothesis.

## Sources

- S. Ansumali, S. Kaushal, A. Kumar, M. K. Prakash and M. Vidyasagar, "Modelling a pandemic with asymptomatic patients, impact of lockdown and herd immunity, with applications to SARS-CoV-2", Annual Reviews in Control 50 (2020), 432–447, Section 3, Theorem 5, <https://doi.org/10.1016/j.arcontrol.2020.10.003>, PMCID: PMC7546280.
