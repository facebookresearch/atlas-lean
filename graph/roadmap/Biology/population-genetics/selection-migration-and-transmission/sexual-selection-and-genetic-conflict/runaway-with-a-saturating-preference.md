# Runaway with a saturating preference tends to an equilibrium

Let $G,B,\omega>0$ and $\theta\in\mathbb R$ with $G\le2\omega^2$, and let $\psi\colon\mathbb R\to\mathbb R$ be continuously differentiable, odd and bounded, $|\psi|\le K$, with $\psi'>0$ and with $\psi'$ strictly decreasing on $[0,\infty)$, for instance $\psi(y)=K\tanh(ay/K)$. Put $a=\psi'(0)$. For real trait and preference means $z_t,y_t$ let

$$
\binom{z_{t+1}-z_t}{y_{t+1}-y_t}=\tfrac12\binom GB u_t,\qquad u_t=\psi(y_t)-\frac{z_t-\theta}{\omega^2}.
$$

This is the [linear preference–trait model](runaway-criterion-in-a-linear-model-of-female-pr.md) with the selection $ay$ exerted by the preference $y$ replaced by a bounded function of $y$.

1. The equilibria are the points of the curve $z=\theta+\omega^2\psi(y)$. Along every trajectory $Bz_t-Gy_t$ is constant, $z_t$ and $y_t$ are monotone in the same direction, and $(z_t,y_t)$ converges to an equilibrium. In particular $|z_t-\theta|\le\max(|z_0-\theta|,\omega^2K)$ for all $t$.
2. If $aB\le G/\omega^2$, then every line $Bz-Gy=c$ contains exactly one equilibrium, and all trajectories on this line converge to it.
3. If $aB>G/\omega^2$, there is exactly one $y_c>0$ with $\psi'(y_c)=G/(B\omega^2)$. The equilibria with $|y|<y_c$ are unstable: every trajectory that starts on the line $Bz-Gy=c$ through such a point, near the point but not at it, converges to an equilibrium with $|y|>y_c$. An equilibrium with $|y|>y_c$ attracts all trajectories that start near it on its line. The line through $(\theta,0)$ contains exactly three equilibria, and a trajectory on it with $y_0>0$ converges to the one with $y>0$.

So the condition $aB>G/\omega^2$, under which the linear model runs away without bound, here means that the trait and the preference leave a neighbourhood of an unstable equilibrium together and tend to another equilibrium, where the trait is at a distance of at most $\omega^2K$ from its optimum $\theta$.

## Depends on

None.

## Proof depends on

- [Monotone families converge to their bounded supremum](../../../../Topology/ordered-topological-spaces/bounded-monotone-families-converge-to-their-supr/monotone-families-converge-to-their-bounded-supr.md), for the convergence of the monotone and bounded sequences $y_t$, and of $\psi'(y)$ as $y\to\infty$; the nonincreasing case follows by a change of sign.
- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md), for the zeros of $g$ and of $\psi'-G/(B\omega^2)$.
- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md), for strict monotonicity of $F$ and $g$ on intervals where their derivatives have a sign at interior points, and for the growth $\psi(y)\ge\psi(0)+Ly$ when $\psi'\ge L$ on $[0,\infty)$.
- The intermediate value theorem for a function decreasing from a positive to a negative value, applied to $-g$ or in the form with reversed endpoint values (plain text; Mathlib, `intermediate_value_Icc'`).
- Differentiation rules for $F$ and $g$, and for the evenness of $\psi'$: sums, differences, constant multiples and added constants of differentiable functions, the identity, and the chain rule for $y\mapsto\psi(-y)$, which gives $-\psi'(-y)=-\psi'(y)$ from $\psi(-y)=-\psi(y)$ by uniqueness of the derivative (plain text; Mathlib, `HasDerivAt.add`, `HasDerivAt.sub`, `HasDerivAt.const_mul`, `HasDerivAt.add_const`, `HasDerivAt.const_sub`, `hasDerivAt_id`, `HasDerivAt.comp`, `hasDerivAt_neg`, `HasDerivAt.neg`, `HasDerivAt.unique`); strict monotonicity from the sign of the derivative at interior points (plain text; Mathlib, `strictMonoOn_of_deriv_pos`, `strictAntiOn_of_deriv_neg`).
- If $y_t\to y^*$, then $y_{t+1}\to y^*$ and, $F$ being continuous, $F(y_t)\to F(y^*)$, so $F(y^*)=y^*$ by uniqueness of limits (plain text; Mathlib, `Filter.tendsto_add_atTop_iff_nat`, `Continuous.tendsto`, `Filter.Tendsto.comp`, `tendsto_nhds_unique`).
- A monotone sequence lies between its first term and its limit, and $|x-\theta|\le M$ exactly when $\theta-M\le x\le\theta+M$ (plain text; Mathlib, `Monotone.ge_of_tendsto`, `Antitone.le_of_tendsto`, `abs_le`).

## Expansion

- Formalize the statement.

## Related topics

- [Stability and runaway in a linear preference–trait model](runaway-criterion-in-a-linear-model-of-female-pr.md)

## Sources

- The model is defined here, and the statement is derived here.
