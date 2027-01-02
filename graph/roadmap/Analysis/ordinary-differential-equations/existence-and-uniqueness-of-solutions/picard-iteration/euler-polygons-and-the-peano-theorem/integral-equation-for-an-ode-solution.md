# The integral equation for an ODE solution

Let $E$ be a real Banach space, $B\subseteq E$, and $t_0,t\in\mathbb R$. Put $J=[\min(t_0,t),\max(t_0,t)]$. Suppose $f:\mathbb R\times E\to E$ is continuous on $J\times B$ and $x:\mathbb R\to E$ maps $J$ into $B$.

Assume that at every $s\in J$, $x$ has derivative $f(s,x(s))$ within $J$. This means the ordinary derivative in the interior and the one-sided derivative from inside $J$ at each endpoint of a nondegenerate interval. Then

$$
x(t_0)+\int_{t_0}^t f(s,x(s))\,ds=x(t).
$$

The Lebesgue integral is oriented, so for $t<t_0$ it is the negative of the integral from $t$ to $t_0$. If $t=t_0$, the derivative condition within $J$ is vacuous and the integral is zero.

## Sources

- Mathlib, [`ODE.picard_eq_of_hasDerivAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/ODE/PicardLindelof.lean#L502-L506).
