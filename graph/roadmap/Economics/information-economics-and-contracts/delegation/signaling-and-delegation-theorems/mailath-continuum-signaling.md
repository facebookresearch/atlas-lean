# Mailath separating equilibria with a continuum of types

With a continuum of types, single crossing and smoothness, any separating incentive-compatible signaling strategy is differentiable and solves a first-order differential equation whose initial condition is the lowest type's full-information choice, so it is unique.

**Setting.** Types $t\in T=[\underline{t},\overline{t}]$. A sender of type $t$ believed to be type $\hat t$ who sends $x\in\mathbb{R}$ gets $V(t,\hat t,x)$, with $V$ of class $C^2$ and:

- $V_2>0$ (being thought a higher type is better);
- for each $t$, $x\mapsto V(t,t,x)$ has a unique maximizer $\tau(t)$, with $V_{33}(t,t,\tau(t))<0$;
- single crossing: $V_3(t,\hat t,x)/V_2(t,\hat t,x)$ is strictly increasing in $t$;
- $V_{13}(t,t,x)\ne0$ for all $t$ and $x$.

A separating strategy $\sigma:T\to\mathbb{R}$ is one-to-one and incentive compatible: $t\in\arg\max_{t'\in T}V(t,t',\sigma(t'))$ for all $t$.

**Theorem (Mailath 1987).** If $\sigma$ is separating and $\sigma(\underline{t})=\tau(\underline{t})$, then $\sigma$ is continuous on $T$, differentiable on $(\underline{t},\overline{t}]$, satisfies $\sigma(t)\ne\tau(t)$ for $t>\underline{t}$, and

$$
\sigma'(t)=-\frac{V_2(t,t,\sigma(t))}{V_3(t,t,\sigma(t))},\qquad t\in(\underline{t},\overline{t}].
$$

These are necessary conditions for a separating strategy with the stated initial value. Existence of a separating incentive-compatible strategy requires global conditions in addition to the listed local differentiability and single-crossing assumptions.

**Conventions.** The equation is singular at $\underline{t}$ because $V_3(\underline{t},\underline{t},\tau(\underline{t}))=0$; the solution is the one leaving $\tau(\underline{t})$ on the side where $V_3$ has the sign making $\sigma$ increasing.

## Expansion

- Incentive compatibility and single crossing give monotonicity and then continuity of $\sigma$.
- Difference quotients of the incentive inequalities squeeze to the differential equation where $V_3\ne0$.
- Analyze the singular initial point to prove existence and uniqueness, then verify global incentive compatibility from single crossing.

## Depends on

- [Monotone signaling game](monotone-signaling-game.md)

## Proof depends on

- [Monotone signaling game](monotone-signaling-game.md)

## Sources

- [Mailath (1987), Incentive Compatibility in Signaling Games with a Continuum of Types, Econometrica 55, 1349–1365](https://doi.org/10.2307/1913560)
