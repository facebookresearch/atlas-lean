# Enthalpy balance along a parallel-flow exchanger

Let $L\ge 0$ and let $\dot m_h,\dot m_c,U,P$ be real constants. For each stream $i\in\{h,c\}$ let $c_i,H_i:\mathbb R\to\mathbb R$ satisfy $H_i'(s)=\dot m_i c_i(s)$ at every real temperature $s$. Let $T_h,T_c:[0,L]\to\mathbb R$ be continuous temperature profiles.

At every $x\in[0,L)$ suppose both right derivatives $D_+T_i(x)$ exist, where $D_+T_i(x)$ is the limit of $(T_i(x+t)-T_i(x))/t$ as $t\downarrow0$. Assume the two rates obey

$$
\begin{aligned}
\dot m_h c_h(T_h(x))D_+T_h(x)&=-UP\bigl(T_h(x)-T_c(x)\bigr),\\
\dot m_c c_c(T_c(x))D_+T_c(x)&= UP\bigl(T_h(x)-T_c(x)\bigr).
\end{aligned}
$$

Then the hot stream's enthalpy loss equals the cold stream's gain at every position $x\in[0,L]$:

$$
H_h(T_h(0))-H_h(T_h(x))=H_c(T_c(x))-H_c(T_c(0)).
$$

For $L=0$ both differences are zero. These are signed differences; no temperature ordering is assumed.

## Depends on

- [A derivative vector at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md), for the derivatives of $H_h$ and $H_c$

## Proof depends on

- [A derivative vector within a set](../../../calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/derivative-vector-within-a-set.md), with the slope characterization (Mathlib, `hasDerivWithinAt_iff_tendsto_slope`): the right derivative $D_+T_i(x)$ is the derivative of $T_i$ at $x$ within $[x,\infty)$
- The chain rule for a derivative within a set (Mathlib, `HasDerivAt.comp_hasDerivWithinAt`), with the set $[x,\infty)$, for the right derivatives of $H_h\circ T_h$ and $H_c\circ T_c$
- [A function with a derivative at a point is continuous there](../../../calculus-in-normed-spaces/frechet-derivatives/a-function-with-a-derivative-at-a-point-is-continuous-there.md), for the continuity of $H_h$ and $H_c$ and so of the total enthalpy on $[0,L]$
- [Constancy from a zero right derivative](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/constancy-from-a-zero-right-derivative.md)

## Expansion

The one-sided chain rule is Mathlib's chain rule within the half-line $[x,\infty)$, and the other steps have pages; all are listed above. No further steps need pages.

## Sources

The balance is derived here from the displayed hypotheses. The one-sided derivative convention is Mathlib’s [`HasDerivWithinAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Basic.lean#L119-L131) on $[x,\infty)$, used only for $x<L$.
