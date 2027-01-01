# Monotone convergence of Ramsey capital with isoelastic utility

Consider a discrete-time Ramsey–Cass–Koopmans economy with production $f$, discount factor $0<\beta<1$ and depreciation rate $0<\delta\le 1$. Labor is fixed at one. For an elasticity of intertemporal substitution $\theta>0$ with $\theta\ne 1$, period utility at consumption $c>0$ is

$$
u(c)=\frac{c^{1-1/\theta}-1}{1-1/\theta}.
$$

Let $k^*>0$ be the modified golden-rule stock, so $f'(k^*)=1/\beta-1+\delta$. Let $G:(0,\infty)\to(0,\infty)$ be the planner's optimal capital policy: from each $k_0>0$, the path given for $t=0,1,\ldots$ by

$$
k_{t+1}=G(k_t),\qquad c_t=f(k_t)+(1-\delta)k_t-k_{t+1}
$$

is optimal for the discounted utility criterion of the economy.

At $k^*$ the policy satisfies $G(k^*)=k^*$. Away from $k^*$ the capital stock approaches it without crossing it:

- If $0<k_0<k^*$, then $k_t<k_{t+1}<k^*$ for every $t$ and $k_t\to k^*$.
- If $k_0>k^*$, then $k^*<k_{t+1}<k_t$ for every $t$ and $k_t\to k^*$.

## Depends on

- [Ramsey–Cass–Koopmans neoclassical optimal growth model](ramsey-cass-koopmans-economy.md) for the production assumptions, feasible paths and planner’s objective.
- [CRRA (isoelastic) utility](../../../choice-and-utility/arrow-pratt-measures-of-risk-aversion/crra-utility.md) with parameter $1/\theta$ and utility normalized to zero at $c=1$.
- [Convergence to a real limit](../../../../Analysis/sequences-and-series/limits-of-real-sequences/limit.md) for the capital sequence.

## Proof depends on

- [Ramsey Euler equation and the modified golden rule](ramsey-euler-equation-and-modified-golden-rule.md) for the positive steady state.
- [Convergence criterion for monotone real sequences](../../../../Analysis/sequences-and-series/limits-of-real-sequences/monotone-convergence.md) for existence of the limit once the policy bounds hold.

## Sources

- George-Marios Angeletos, [*Economic Growth: Lecture Notes*, Chapter 3, “The Neoclassical Growth Model”](https://ocw.mit.edu/courses/14-451-macroeconomic-theory-i-spring-2007/notes_ch_3.pdf), MIT OpenCourseWare 14.451, Spring 2007, §§3.1.1–3.1.2, pp. 78–81, and §3.1.5, pp. 91–92, for the planner and notation $G$; §3.3, Proposition 15, p. 118, for the discount rate; §3.5, pp. 122–123, for fixed labor, preferences and the steady state; Proposition 17, p. 124, first sentence and the policy inequalities in its proof, for capital.
